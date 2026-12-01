module DSL.GateRenaming

import Control.Function
import public Data.DPair
import Data.Fin
import Data.Vect
import DSL.Core
import public DSL.Gates

%default total

public export
mapGateOperands : (Fin n -> Fin m) -> (k ** Vect k (Fin n)) -> (k ** Vect k (Fin m))
mapGateOperands rename operands = (fst operands ** map rename (snd operands))

0 mapAppendedWires : (rename : a -> b) -> (left : Vect k a) -> (right : Vect j a) ->
  map rename left ++ map rename right = map rename (left ++ right)
mapAppendedWires rename [] right = Refl
mapAppendedWires rename (wire :: rest) right =
  cong (rename wire ::) (mapAppendedWires rename rest right)

-- Build the renamed gate and its operand proof in the same traversal. A parent
-- Controlled constructor uses the inner proof to transport its disjointness.
public export
renameGateWithOperands : (rename : Fin n -> Fin m) -> {auto 0 injectivity : Injective rename} ->
  (gate : UnitaryGate n) ->
  Subset (UnitaryGate m) (\renamed => wiresUnitary renamed = mapGateOperands rename (wiresUnitary gate))
renameGateWithOperands rename (Id q) = Element (Id (rename q)) Refl
renameGateWithOperands rename (X q) = Element (X (rename q)) Refl
renameGateWithOperands rename (Y q) = Element (Y (rename q)) Refl
renameGateWithOperands rename (Z q) = Element (Z (rename q)) Refl
renameGateWithOperands rename (H q) = Element (H (rename q)) Refl
renameGateWithOperands rename (S q) = Element (S (rename q)) Refl
renameGateWithOperands rename (SDG q) = Element (SDG (rename q)) Refl
renameGateWithOperands rename (T q) = Element (T (rename q)) Refl
renameGateWithOperands rename (TDG q) = Element (TDG (rename q)) Refl
renameGateWithOperands rename (SX q) = Element (SX (rename q)) Refl
renameGateWithOperands rename (SXDG q) = Element (SXDG (rename q)) Refl
renameGateWithOperands rename (RX angle q) = Element (RX angle (rename q)) Refl
renameGateWithOperands rename (RY angle q) = Element (RY angle (rename q)) Refl
renameGateWithOperands rename (RZ angle q) = Element (RZ angle (rename q)) Refl
renameGateWithOperands rename (U theta phi lambda q) = Element (U theta phi lambda (rename q)) Refl
renameGateWithOperands rename (U1 angle q) = Element (U1 angle (rename q)) Refl
renameGateWithOperands rename (U2 phi lambda q) = Element (U2 phi lambda (rename q)) Refl
renameGateWithOperands rename (U3 theta phi lambda q) = Element (U3 theta phi lambda (rename q)) Refl
renameGateWithOperands rename (CX c t {neq}) =
  Element (CX (rename c) (rename t) {neq = neq . injective}) Refl
renameGateWithOperands rename (CY c t {neq}) =
  Element (CY (rename c) (rename t) {neq = neq . injective}) Refl
renameGateWithOperands rename (CZ c t {neq}) =
  Element (CZ (rename c) (rename t) {neq = neq . injective}) Refl
renameGateWithOperands rename (CH c t {neq}) =
  Element (CH (rename c) (rename t) {neq = neq . injective}) Refl
renameGateWithOperands rename (CS c t {neq}) =
  Element (CS (rename c) (rename t) {neq = neq . injective}) Refl
renameGateWithOperands rename (CSDG c t {neq}) =
  Element (CSDG (rename c) (rename t) {neq = neq . injective}) Refl
renameGateWithOperands rename (CT c t {neq}) =
  Element (CT (rename c) (rename t) {neq = neq . injective}) Refl
renameGateWithOperands rename (CTDG c t {neq}) =
  Element (CTDG (rename c) (rename t) {neq = neq . injective}) Refl
renameGateWithOperands rename (CSX c t {neq}) =
  Element (CSX (rename c) (rename t) {neq = neq . injective}) Refl
renameGateWithOperands rename (CSXDG c t {neq}) =
  Element (CSXDG (rename c) (rename t) {neq = neq . injective}) Refl
renameGateWithOperands rename (CRX angle c t {neq}) =
  Element (CRX angle (rename c) (rename t) {neq = neq . injective}) Refl
renameGateWithOperands rename (CRY angle c t {neq}) =
  Element (CRY angle (rename c) (rename t) {neq = neq . injective}) Refl
renameGateWithOperands rename (CRZ angle c t {neq}) =
  Element (CRZ angle (rename c) (rename t) {neq = neq . injective}) Refl
renameGateWithOperands rename (CU1 angle c t {neq}) =
  Element (CU1 angle (rename c) (rename t) {neq = neq . injective}) Refl
renameGateWithOperands rename (CU2 phi lambda c t {neq}) =
  Element (CU2 phi lambda (rename c) (rename t) {neq = neq . injective}) Refl
renameGateWithOperands rename (CU3 theta phi lambda c t {neq}) =
  Element (CU3 theta phi lambda (rename c) (rename t) {neq = neq . injective}) Refl
renameGateWithOperands rename (SWAP a b {neq}) =
  Element (SWAP (rename a) (rename b) {neq = neq . injective}) Refl
renameGateWithOperands rename (RXX angle a b {neq}) =
  Element (RXX angle (rename a) (rename b) {neq = neq . injective}) Refl
renameGateWithOperands rename (RYY angle a b {neq}) =
  Element (RYY angle (rename a) (rename b) {neq = neq . injective}) Refl
renameGateWithOperands rename (RZZ angle a b {neq}) =
  Element (RZZ angle (rename a) (rename b) {neq = neq . injective}) Refl
renameGateWithOperands rename (RZX angle a b {neq}) =
  Element (RZX angle (rename a) (rename b) {neq = neq . injective}) Refl
renameGateWithOperands rename (CCX c1 c2 t {d12} {d1t} {d2t}) =
  Element (CCX (rename c1) (rename c2) (rename t)
           {d12 = d12 . injective} {d1t = d1t . injective} {d2t = d2t . injective}) Refl
renameGateWithOperands rename (CSWAP c a b {ab} {ca} {cb}) =
  Element (CSWAP (rename c) (rename a) (rename b)
           {ab = ab . injective} {ca = ca . injective} {cb = cb . injective}) Refl
renameGateWithOperands rename (Controlled {k} controls states inner {hasControls} {distinct} {disjoint}) =
  let Element renamed sameOperands = renameGateWithOperands rename inner
  in Element (Controlled (map rename controls) states renamed
               {hasControls}
               {distinct = mapPreservesAllDistinct rename distinct}
               {disjoint = rewrite sameOperands in mapPreservesDisjoint rename disjoint})
       (trans (cong (prependControlWiresToInnerWires (map rename controls)) sameOperands)
              (cong (MkDPair (k + fst (wiresUnitary inner))) (mapAppendedWires rename controls (snd (wiresUnitary inner)))))

public export
renameUnitaryWires : (rename : Fin n -> Fin m) -> {auto 0 injectivity : Injective rename} ->
                     UnitaryGate n -> UnitaryGate m
renameUnitaryWires rename gate = (renameGateWithOperands rename gate).fst

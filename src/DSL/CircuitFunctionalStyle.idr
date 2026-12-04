module DSL.CircuitFunctionalStyle

import Data.Fin
import Data.Vect
import DSL.Circuit
import public DSL.Control
import DSL.Core
import DSL.Gates

%default total

-- 1-qbit Clifford + T gates
public export
identity : {0 ctx : ClassicalContext} ->
           {0 inputWidth : Nat} ->
           {0 outputWidth : Nat} ->
           (q : Fin outputWidth) ->
           Circuit ctx inputWidth outputWidth UnitType ->
           Circuit ctx inputWidth outputWidth UnitType
identity q circ = Sequence circ (SingleGate (Id q))

public export
x : {0 ctx : ClassicalContext} ->
    {0 inputWidth : Nat} ->
    {0 outputWidth : Nat} ->
    (q : Fin outputWidth) ->
    Circuit ctx inputWidth outputWidth UnitType ->
    Circuit ctx inputWidth outputWidth UnitType
x q circ = Sequence circ (SingleGate (X q))

public export
y : {0 ctx : ClassicalContext} ->
    {0 inputWidth : Nat} ->
    {0 outputWidth : Nat} ->
    (q : Fin outputWidth) ->
    Circuit ctx inputWidth outputWidth UnitType ->
    Circuit ctx inputWidth outputWidth UnitType
y q circ = Sequence circ (SingleGate (Y q))

public export
z : {0 ctx : ClassicalContext} ->
    {0 inputWidth : Nat} ->
    {0 outputWidth : Nat} ->
    (q : Fin outputWidth) ->
    Circuit ctx inputWidth outputWidth UnitType ->
    Circuit ctx inputWidth outputWidth UnitType
z q circ = Sequence circ (SingleGate (Z q))

public export
h : {0 ctx : ClassicalContext} ->
           {0 inputWidth : Nat} ->
           {0 outputWidth : Nat} ->
           (q : Fin outputWidth) ->
           Circuit ctx inputWidth outputWidth UnitType ->
           Circuit ctx inputWidth outputWidth UnitType
h q circ = Sequence circ (SingleGate (H q))

public export
s : {0 ctx : ClassicalContext} ->
    {0 inputWidth : Nat} ->
    {0 outputWidth : Nat} ->
    (q : Fin outputWidth) ->
    Circuit ctx inputWidth outputWidth UnitType ->
    Circuit ctx inputWidth outputWidth UnitType
s q circ = Sequence circ (SingleGate (S q))

public export
t : {0 ctx : ClassicalContext} ->
    {0 inputWidth : Nat} ->
    {0 outputWidth : Nat} ->
    (q : Fin outputWidth) ->
    Circuit ctx inputWidth outputWidth UnitType ->
    Circuit ctx inputWidth outputWidth UnitType
t q circ = Sequence circ (SingleGate (T q))

public export
sdg : {0 ctx : ClassicalContext} ->
       {0 inputWidth : Nat} ->
       {0 outputWidth : Nat} ->
       (q : Fin outputWidth) ->
       Circuit ctx inputWidth outputWidth UnitType ->
       Circuit ctx inputWidth outputWidth UnitType
sdg q circ = Sequence circ (SingleGate (SDG q))

public export
tdg : {0 ctx : ClassicalContext} ->
       {0 inputWidth : Nat} ->
       {0 outputWidth : Nat} ->
       (q : Fin outputWidth) ->
       Circuit ctx inputWidth outputWidth UnitType ->
       Circuit ctx inputWidth outputWidth UnitType
tdg q circ = Sequence circ (SingleGate (TDG q))

public export
sx : {0 ctx : ClassicalContext} ->
     {0 inputWidth : Nat} ->
     {0 outputWidth : Nat} ->
     (q : Fin outputWidth) ->
     Circuit ctx inputWidth outputWidth UnitType ->
     Circuit ctx inputWidth outputWidth UnitType
sx q circ = Sequence circ (SingleGate (SX q))

public export
sxdg : {0 ctx : ClassicalContext} ->
        {0 inputWidth : Nat} ->
        {0 outputWidth : Nat} ->
        (q : Fin outputWidth) ->
        Circuit ctx inputWidth outputWidth UnitType ->
        Circuit ctx inputWidth outputWidth UnitType
sxdg q circ = Sequence circ (SingleGate (SXDG q))


-- Rotation gates
public export
rx : {0 ctx : ClassicalContext} ->
     {0 inputWidth : Nat} ->
     {0 outputWidth : Nat} ->
     Radians ->
     (q : Fin outputWidth) ->
     Circuit ctx inputWidth outputWidth UnitType ->
     Circuit ctx inputWidth outputWidth UnitType
rx angle q circ = Sequence circ (SingleGate (RX angle q))

public export
ry : {0 ctx : ClassicalContext} ->
     {0 inputWidth : Nat} ->
     {0 outputWidth : Nat} ->
     Radians ->
     (q : Fin outputWidth) ->
     Circuit ctx inputWidth outputWidth UnitType ->
     Circuit ctx inputWidth outputWidth UnitType
ry angle q circ = Sequence circ (SingleGate (RY angle q))

public export
rz : {0 ctx : ClassicalContext} ->
     {0 inputWidth : Nat} ->
     {0 outputWidth : Nat} ->
     Radians ->
     (q : Fin outputWidth) ->
     Circuit ctx inputWidth outputWidth UnitType ->
     Circuit ctx inputWidth outputWidth UnitType
rz angle q circ = Sequence circ (SingleGate (RZ angle q))


-- U-family gates
public export
u : {0 ctx : ClassicalContext} ->
    {0 inputWidth : Nat} ->
    {0 outputWidth : Nat} ->
    Radians ->
    Radians ->
    Radians ->
    (q : Fin outputWidth) ->
    Circuit ctx inputWidth outputWidth UnitType ->
    Circuit ctx inputWidth outputWidth UnitType
u theta phi lambda q circ = Sequence circ (SingleGate (U theta phi lambda q))

public export
u1 : {0 ctx : ClassicalContext} ->
     {0 inputWidth : Nat} ->
     {0 outputWidth : Nat} ->
     Radians ->
     (q : Fin outputWidth) ->
     Circuit ctx inputWidth outputWidth UnitType ->
     Circuit ctx inputWidth outputWidth UnitType
u1 lambda q circ = Sequence circ (SingleGate (U1 lambda q))

public export
u2 : {0 ctx : ClassicalContext} ->
     {0 inputWidth : Nat} ->
     {0 outputWidth : Nat} ->
     Radians ->
     Radians ->
     (q : Fin outputWidth) ->
     Circuit ctx inputWidth outputWidth UnitType ->
     Circuit ctx inputWidth outputWidth UnitType
u2 phi lambda q circ = Sequence circ (SingleGate (U2 phi lambda q))


public export
u3 : {0 ctx : ClassicalContext} ->
     {0 inputWidth : Nat} ->
     {0 outputWidth : Nat} ->
     Radians ->
     Radians ->
     Radians ->
     (q : Fin outputWidth) ->
     Circuit ctx inputWidth outputWidth UnitType ->
     Circuit ctx inputWidth outputWidth UnitType
u3 theta phi lambda q circ = Sequence circ (SingleGate (U3 theta phi lambda q))

-- Global phase: it uses no wire, so it takes only the angle.
public export
gphase : {0 ctx : ClassicalContext} ->
         {0 inputWidth : Nat} ->
         {0 outputWidth : Nat} ->
         Radians ->
         Circuit ctx inputWidth outputWidth UnitType ->
         Circuit ctx inputWidth outputWidth UnitType
gphase angle circ = Sequence circ (SingleGate (GPHASE angle))

-- Phase gate: a global phase controlled by q.
public export
p : {0 ctx : ClassicalContext} ->
    {0 inputWidth : Nat} ->
    {0 outputWidth : Nat} ->
    Radians ->
    (q : Fin outputWidth) ->
    Circuit ctx inputWidth outputWidth UnitType ->
    Circuit ctx inputWidth outputWidth UnitType
p lambda q circ = Sequence circ (SingleGate (P lambda q))


-- Additional operations

-- Measures wire q and returns the outcome: the outcome is bound as the
-- innermost variable, Here, and that variable becomes the circuit's result.
-- Like the gate helpers it extends a chain, but it must be the last one applied.
public export
measure : {0 ctx : ClassicalContext} ->
          {0 inputWidth : Nat} ->
          {0 outputWidth : Nat} ->
          (q : Fin outputWidth) ->
          Circuit ctx inputWidth outputWidth UnitType ->
          Circuit ctx inputWidth outputWidth BitType
measure q circ = Sequence circ (Bind (Measure q) (Return Here))

-- Measures distinct wires together and returns the array of outcomes, bound
-- and returned in the same way as measure.
public export
measureRegister : {0 ctx : ClassicalContext} ->
               {0 inputWidth : Nat} ->
               {0 outputWidth : Nat} ->
               {k : Nat} ->
               (wires : Vect k (Fin outputWidth)) ->
               {auto 0 distinct : AllDistinct wires} ->
               Circuit ctx inputWidth outputWidth UnitType ->
               Circuit ctx inputWidth outputWidth (BitArrayType k)
measureRegister wires circ = Sequence circ (Bind (MeasureArray wires) (Return Here))

public export
reset : {0 ctx : ClassicalContext} ->
        {0 inputWidth : Nat} ->
        {0 outputWidth : Nat} ->
        (q : Fin outputWidth) ->
        Circuit ctx inputWidth outputWidth UnitType ->
        Circuit ctx inputWidth outputWidth UnitType
reset q circ = Sequence circ (Reset q)

-- Removes wire q, so the circuit has one output wire fewer.
public export
discard : {0 ctx : ClassicalContext} ->
          {0 inputWidth : Nat} ->
          {0 outputWidth : Nat} ->
          (q : Fin (S outputWidth)) ->
          Circuit ctx inputWidth (S outputWidth) UnitType ->
          Circuit ctx inputWidth outputWidth UnitType
discard q circ = Sequence circ (DiscardQubit q)

-- Appends one fresh qubit per initial state, in list order, so the circuit
-- has that many more output wires.
public export
allocate : {0 ctx : ClassicalContext} ->
           {0 inputWidth : Nat} ->
           {0 outputWidth : Nat} ->
           (states : List QState) ->
           Circuit ctx inputWidth outputWidth UnitType ->
           Circuit ctx inputWidth (outputWidth + length states) UnitType
allocate states circ = Sequence circ (AllocateQubits states)

-- Runs two circuits side by side after the circuit built so far: the left one
-- on its first output wires, the right one on the remaining output wires.
public export
parallel : {0 ctx : ClassicalContext} ->
           {0 inputWidth : Nat} ->
           {leftInputWidth, leftOutputWidth : Nat} ->
           {0 rightInputWidth, rightOutputWidth : Nat} ->
           Circuit ctx leftInputWidth leftOutputWidth UnitType ->
           Circuit ctx rightInputWidth rightOutputWidth UnitType ->
           Circuit ctx inputWidth (leftInputWidth + rightInputWidth) UnitType ->
           Circuit ctx inputWidth (leftOutputWidth + rightOutputWidth) UnitType
parallel left right circ = Sequence circ (Parallel left right)


-- Two-qbit gates
public export
cx : {0 ctx : ClassicalContext} ->
       {0 inputWidth : Nat} ->
       {0 outputWidth : Nat} ->
       (c, t : Fin outputWidth) ->
       {auto 0 neq : Not (c = t)} ->
       Circuit ctx inputWidth outputWidth UnitType ->
       Circuit ctx inputWidth outputWidth UnitType
cx c t circ = Sequence circ (SingleGate (CX c t))

public export
cy : {0 ctx : ClassicalContext} ->
        {0 inputWidth : Nat} ->
        {0 outputWidth : Nat} ->
        (c, t : Fin outputWidth) ->
        {auto 0 neq : Not (c = t)} ->
        Circuit ctx inputWidth outputWidth UnitType ->
        Circuit ctx inputWidth outputWidth UnitType
cy c t circ = Sequence circ (SingleGate (CY c t))

public export
cz : {0 ctx : ClassicalContext} ->
        {0 inputWidth : Nat} ->
        {0 outputWidth : Nat} ->
        (c, t : Fin outputWidth) ->
        {auto 0 neq : Not (c = t)} ->
        Circuit ctx inputWidth outputWidth UnitType ->
        Circuit ctx inputWidth outputWidth UnitType
cz c t circ = Sequence circ (SingleGate (CZ c t))

public export
swap : {0 ctx : ClassicalContext} ->
       {0 inputWidth : Nat} ->
       {0 outputWidth : Nat} ->
       (a, b : Fin outputWidth) ->
       {auto 0 neq : Not (a = b)} ->
       Circuit ctx inputWidth outputWidth UnitType ->
       Circuit ctx inputWidth outputWidth UnitType
swap a b circ = Sequence circ (SingleGate (SWAP a b))

public export
ch : {0 ctx : ClassicalContext} ->
        {0 inputWidth : Nat} ->
        {0 outputWidth : Nat} ->
        (c, t : Fin outputWidth) ->
        {auto 0 neq : Not (c = t)} ->
        Circuit ctx inputWidth outputWidth UnitType ->
        Circuit ctx inputWidth outputWidth UnitType
ch c t circ = Sequence circ (SingleGate (CH c t))

public export
cs : {0 ctx : ClassicalContext} ->
        {0 inputWidth : Nat} ->
        {0 outputWidth : Nat} ->
        (c, t : Fin outputWidth) ->
        {auto 0 neq : Not (c = t)} ->
        Circuit ctx inputWidth outputWidth UnitType ->
        Circuit ctx inputWidth outputWidth UnitType
cs c t circ = Sequence circ (SingleGate (CS c t))

public export
csdg : {0 ctx : ClassicalContext} ->
           {0 inputWidth : Nat} ->
           {0 outputWidth : Nat} ->
           (c, t : Fin outputWidth) ->
           {auto 0 neq : Not (c = t)} ->
           Circuit ctx inputWidth outputWidth UnitType ->
           Circuit ctx inputWidth outputWidth UnitType
csdg c t circ = Sequence circ (SingleGate (CSDG c t))

public export
ct : {0 ctx : ClassicalContext} ->
        {0 inputWidth : Nat} ->
        {0 outputWidth : Nat} ->
        (c, t : Fin outputWidth) ->
        {auto 0 neq : Not (c = t)} ->
        Circuit ctx inputWidth outputWidth UnitType ->
        Circuit ctx inputWidth outputWidth UnitType
ct c t circ = Sequence circ (SingleGate (CT c t))

public export
ctdg : {0 ctx : ClassicalContext} ->
           {0 inputWidth : Nat} ->
           {0 outputWidth : Nat} ->
           (c, t : Fin outputWidth) ->
           {auto 0 neq : Not (c = t)} ->
           Circuit ctx inputWidth outputWidth UnitType ->
           Circuit ctx inputWidth outputWidth UnitType
ctdg c t circ = Sequence circ (SingleGate (CTDG c t))

public export
csx : {0 ctx : ClassicalContext} ->
         {0 inputWidth : Nat} ->
         {0 outputWidth : Nat} ->
         (c, t : Fin outputWidth) ->
         {auto 0 neq : Not (c = t)} ->
         Circuit ctx inputWidth outputWidth UnitType ->
         Circuit ctx inputWidth outputWidth UnitType
csx c t circ = Sequence circ (SingleGate (CSX c t))

public export
csxdg : {0 ctx : ClassicalContext} ->
            {0 inputWidth : Nat} ->
            {0 outputWidth : Nat} ->
            (c, t : Fin outputWidth) ->
            {auto 0 neq : Not (c = t)} ->
            Circuit ctx inputWidth outputWidth UnitType ->
            Circuit ctx inputWidth outputWidth UnitType
csxdg c t circ = Sequence circ (SingleGate (CSXDG c t))


-- ctrl rotation gates
public export
crx : {0 ctx : ClassicalContext} ->
         {0 inputWidth : Nat} ->
         {0 outputWidth : Nat} ->
         Radians ->
         (c, t : Fin outputWidth) ->
         {auto 0 neq : Not (c = t)} ->
         Circuit ctx inputWidth outputWidth UnitType ->
         Circuit ctx inputWidth outputWidth UnitType
crx angle c t circ = Sequence circ (SingleGate (CRX angle c t))

public export
cry : {0 ctx : ClassicalContext} ->
         {0 inputWidth : Nat} ->
         {0 outputWidth : Nat} ->
         Radians ->
         (c, t : Fin outputWidth) ->
         {auto 0 neq : Not (c = t)} ->
         Circuit ctx inputWidth outputWidth UnitType ->
         Circuit ctx inputWidth outputWidth UnitType
cry angle c t circ = Sequence circ (SingleGate (CRY angle c t))

public export
crz : {0 ctx : ClassicalContext} ->
         {0 inputWidth : Nat} ->
         {0 outputWidth : Nat} ->
         Radians ->
         (c, t : Fin outputWidth) ->
         {auto 0 neq : Not (c = t)} ->
         Circuit ctx inputWidth outputWidth UnitType ->
         Circuit ctx inputWidth outputWidth UnitType
crz angle c t circ = Sequence circ (SingleGate (CRZ angle c t))

-- ctrl U gates
public export
cu1 : {0 ctx : ClassicalContext} ->
         {0 inputWidth : Nat} ->
         {0 outputWidth : Nat} ->
         Radians ->
         (c, t : Fin outputWidth) ->
         {auto 0 neq : Not (c = t)} ->
         Circuit ctx inputWidth outputWidth UnitType ->
         Circuit ctx inputWidth outputWidth UnitType
cu1 lambda c t circ = Sequence circ (SingleGate (CU1 lambda c t))

public export
cu2 : {0 ctx : ClassicalContext} ->
         {0 inputWidth : Nat} ->
         {0 outputWidth : Nat} ->
         Radians ->
         Radians ->
         (c, t : Fin outputWidth) ->
         {auto 0 neq : Not (c = t)} ->
         Circuit ctx inputWidth outputWidth UnitType ->
         Circuit ctx inputWidth outputWidth UnitType
cu2 phi lambda c t circ = Sequence circ (SingleGate (CU2 phi lambda c t))

public export
cu3 : {0 ctx : ClassicalContext} ->
         {0 inputWidth : Nat} ->
         {0 outputWidth : Nat} ->
         Radians ->
         Radians ->
         Radians ->
         (c, t : Fin outputWidth) ->
         {auto 0 neq : Not (c = t)} ->
         Circuit ctx inputWidth outputWidth UnitType ->
         Circuit ctx inputWidth outputWidth UnitType
cu3 theta phi lambda c t circ = Sequence circ (SingleGate (CU3 theta phi lambda c t))

public export
cu : {0 ctx : ClassicalContext} ->
         {0 inputWidth : Nat} ->
         {0 outputWidth : Nat} ->
         Radians ->
         Radians ->
         Radians ->
         Radians ->
         (c, t : Fin outputWidth) ->
         {auto 0 neq : Not (c = t)} ->
         Circuit ctx inputWidth outputWidth UnitType ->
         Circuit ctx inputWidth outputWidth UnitType
cu theta phi lambda gamma c t circ = Sequence circ (SingleGate (CU theta phi lambda gamma c t))

-- Controlled phase gate: a phase gate on t controlled by c.
public export
cp : {0 ctx : ClassicalContext} ->
     {0 inputWidth : Nat} ->
     {0 outputWidth : Nat} ->
     Radians ->
     (c, t : Fin outputWidth) ->
     {auto 0 neq : Not (c = t)} ->
     Circuit ctx inputWidth outputWidth UnitType ->
     Circuit ctx inputWidth outputWidth UnitType
cp lambda c t circ = Sequence circ (SingleGate (CP lambda c t))

-- Two-qbit interaction gates
public export
rxx : {0 ctx : ClassicalContext} ->
      {0 inputWidth : Nat} ->
      {0 outputWidth : Nat} ->
      Radians ->
      (a, b : Fin outputWidth) ->
      {auto 0 neq : Not (a = b)} ->
      Circuit ctx inputWidth outputWidth UnitType ->
      Circuit ctx inputWidth outputWidth UnitType
rxx angle a b circ = Sequence circ (SingleGate (RXX angle a b))

public export
ryy : {0 ctx : ClassicalContext} ->
      {0 inputWidth : Nat} ->
      {0 outputWidth : Nat} ->
      Radians ->
      (a, b : Fin outputWidth) ->
      {auto 0 neq : Not (a = b)} ->
      Circuit ctx inputWidth outputWidth UnitType ->
      Circuit ctx inputWidth outputWidth UnitType
ryy angle a b circ = Sequence circ (SingleGate (RYY angle a b))

public export
rzz : {0 ctx : ClassicalContext} ->
      {0 inputWidth : Nat} ->
      {0 outputWidth : Nat} ->
      Radians ->
      (a, b : Fin outputWidth) ->
      {auto 0 neq : Not (a = b)} ->
      Circuit ctx inputWidth outputWidth UnitType ->
      Circuit ctx inputWidth outputWidth UnitType
rzz angle a b circ = Sequence circ (SingleGate (RZZ angle a b))

public export
rzx : {0 ctx : ClassicalContext} ->
      {0 inputWidth : Nat} ->
      {0 outputWidth : Nat} ->
      Radians ->
      (a, b : Fin outputWidth) ->
      {auto 0 neq : Not (a = b)} ->
      Circuit ctx inputWidth outputWidth UnitType ->
      Circuit ctx inputWidth outputWidth UnitType
rzx angle a b circ = Sequence circ (SingleGate (RZX angle a b))

-- Three-qbit gates
public export
ccx : {0 ctx : ClassicalContext} ->
          {0 inputWidth : Nat} ->
          {0 outputWidth : Nat} ->
          (c1, c2, t : Fin outputWidth) ->
          {auto 0 d12 : Not (c1 = c2)} ->
          {auto 0 d1t : Not (c1 = t)} ->
          {auto 0 d2t : Not (c2 = t)} ->
          Circuit ctx inputWidth outputWidth UnitType ->
          Circuit ctx inputWidth outputWidth UnitType
ccx c1 c2 t circ = Sequence circ (SingleGate (CCX c1 c2 t))

public export
cswap : {0 ctx : ClassicalContext} ->
          {0 inputWidth : Nat} ->
          {0 outputWidth : Nat} ->
          (c, a, b : Fin outputWidth) ->
          {auto 0 ab  : Not (a = b)} ->
          {auto 0 ca  : Not (c = a)} ->
          {auto 0 cb  : Not (c = b)} ->
          Circuit ctx inputWidth outputWidth UnitType ->
          Circuit ctx inputWidth outputWidth UnitType
cswap c a b circ = Sequence circ (SingleGate (CSWAP c a b))

-- Generic multi-controlled gate construction
public export
ctrl : {0 ctx : ClassicalContext} ->
       {0 inputWidth : Nat} ->
       {0 outputWidth : Nat} ->
       {k : Nat} ->
       (cs : Vect k (Fin outputWidth)) ->    -- control wires
       (bs : Vect k QState) ->               -- control wire polarities: 0, 1, +, -, +i, -i
       (inner : UnitaryGate outputWidth) ->  -- gate to be controlled
       {auto 0 hasControls : IsSucc k} ->
       {auto 0 distinct : AllDistinct cs} ->
       {auto 0 disjoint : Disjoint cs (snd (wiresUnitary inner))} ->
       Circuit ctx inputWidth outputWidth UnitType ->
       Circuit ctx inputWidth outputWidth UnitType
ctrl cs bs inner {hasControls} {distinct} {disjoint} circ =
  let uCtrl : UnitaryGate outputWidth
      uCtrl = Controlled cs bs inner
        {hasControls = hasControls}
        {distinct = distinct}
        {disjoint = disjoint}
  in Sequence circ (SingleGate uCtrl)


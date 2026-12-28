# HA chapter 3: actual LES and positive cone projection



Fixed Git revision: `83557766cc91383beb8d514e1de88083b5494b33`; independent audit R02 `a8eb2c963e9919fe82d1f8d7f753b37198a88932`. Entire chapter exact HEAD/R02/worktree SHA256 `f46bf899aee6fbc65bacf6f09dc3c235fcdcd4123cac047933c39a9273d2c7ec`. Chapter 2 also exact, §2.5 lines 110–119 SHA256 `2df42414534d883ab3f52328ca9d4770c096569902beffa1fd5a2d998bf5c405`. Three previously unindexed正文 objects. No exercise record duplicated.



## 定理 3.2 (mathlib)

Exact source lines 39–102, SHA256 `082b75ba50804586c2c9776b828404e374250a35889034e93bbded1fdb35e56a`, id `ha-ch03-theorem-02`.

实际逐项短正合复形列的连接态射、全次长正合、代表提升公式及自然性，全部 Mathlib 直接复用。

整个第三章固定 Git base 83557766cc91383beb8d514e1de88083b5494b33、独立审校 R02 a8eb2c963e9919fe82d1f8d7f753b37198a88932、当前 HEAD、工作树逐字完全一致；另核验第二章全字节一致及2.5链上下次数互换公式。真实 ℤ 次数链复形，任意 ShortComplex S 及逐项 ShortExact，Mathlib shortExact_of_degreewise_shortExact 给真实复形短正合列。ShortExact.δ 定义实际连接态射 H_n(C)→H_{n−1}(A)，homology_exact₁、₂、₃ 三个相邻三项正合覆盖每个次数的完整长列；δ_eq 在任意测试对象的闭元 x₃、p b=x₃、i a=d b 上证原文真实提升公式，liftCycles 与 homologyπ 是实际循环核和商；δ_naturality 对任意短复形列间实际交换图给真实连接自然方块。具体 down ℤ 全套匿名例核验，不新增同义 Mathlib 定义或重复蛇引理。



## 命题 3.3 (proved)

Exact source lines 115–117, SHA256 `a24e5bf6072c7c9ff6da4e69627be3d1d8a42b6ede26817719fab766bbc7690b`, id `ha-ch03-proposition-03`.

源正投影锥短正合列的实际连接态射等于同调映射（无负号）；实际锥无环 iff f 拟同构。

整个第三章固定 Git base 83557766cc91383beb8d514e1de88083b5494b33、独立审校 R02 a8eb2c963e9919fe82d1f8d7f753b37198a88932、当前 HEAD、工作树逐字完全一致；另核验第二章全字节一致及2.5链上下次数互换公式。采用第2章2.5明示等价约定链次数 n=−上链次数 i，源 C[1] 对应 K⟦1⟧；Mathlib 真 mappingCone 的 inl/inr 与 d_snd/d_fst 正好是源的 (D,C[1]) 双积矩阵（跨分量 +f、移位微分 −d）。Mathlib standard distinguished triangle.mor₃ 是负投影，直接拿它将得错误符号，因此 projection 定义为其负数，实际截面 sectionAt 经移位项同构与 inl 的复合，sectionAt_projection 核证正号截面。coneSplit 在每个次数给真实分裂（inr、正投影、snd、正截面）且双积恒等通过实际 ext_from, coneRowExact 用逐项分裂得到真实短正合列。shiftedHomologyIso 是 Mathlib 真移位同调同构。shiftCyclesClosed 从实际移位负微分证明移位循环仍是原复形循环；sectionDifferential 逐 inl 的实际微分公式证提升 (0,y) 的微分精确为 (f y,0)。connecting_eq 将该实际循环、截面与 f y 代入 ShortExact.δ_eq，利用真实 liftCycles_i、移位 homologyπ 公式和同调商自然性、消去实际满的 homologyπ 证明原指定正投影短正合列的连接映射等于 shiftedHomologyIso.hom≫homologyMap f，不借抽象三角同构来替代此箭头。coneAcyclicIffQuasiIso 对全部整数 i 真实使用 LES：锥全次无环使两相邻锥同调零、δ 真同构，再由精确公式得每次 H(f) 同构；反之每次 H(f) 同构推出每次 δ 同构，消去 δ 证明 H(D)→H(cone) 与 H(cone)→H(C[1]) 均为零，middle exact 给 H(cone)=0。完整源双条件及符号。未认领之前具体 3.1、3.2、3.3 练习。



## 命题 3.4 (mathlib)

Exact source lines 119–121, SHA256 `96b078850ab12da9e73b6fc6d97a10e4d4627827a8b20690661e4e16c413239f`, id `ha-ch03-proposition-04`.

任意逐项短正合列的实际映射锥到末项的指定链映射为拟同构；完全复用 Mathlib。

整个第三章固定 Git base 83557766cc91383beb8d514e1de88083b5494b33、独立审校 R02 a8eb2c963e9919fe82d1f8d7f753b37198a88932、当前 HEAD、工作树逐字完全一致；另核验第二章全字节一致及2.5链上下次数互换公式。采用原第2章2.5明确的链/上链互换次数 n=−i；实际 Mathlib mappingCone.descShortComplex 是指定原 B 分量到 C 的 p 和移位 A 分量到 C 的零箭头所构成的真实链映射，inr_f_descShortComplex_f 与 inl_v_descShortComplex_f 在每个整数次数精确给出这两条分量等式，即原 (b,a)↦p b。真实 short exact S 的 quasiIso_descShortComplex 给该特定箭头 QuasiIso，不只对象存在同构；匿名实际核证三条。逐次短正合到复形 ShortExact 的标准桥已作为定理3.2的实际重放。未另重写源所用核收缩证明；这是替代完整 Mathlib 证明。



## Exact anonymous Lean reuses



```lean

import MathLibrary.HomologicalAlgebra.PositiveConeConnectingMap
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
noncomputable section
variable {A : Type*} [Category A] [Abelian A]
variable {S T : ShortComplex (ChainComplex A ℤ)}
-- Theorem 3.2: from literal degreewise short exactness to short exact
-- chain-complex row; actual homology sequence, three exact triples.
example (h : ∀ n, (S.map (eval A (ComplexShape.down ℤ) n)).ShortExact) : S.ShortExact :=
  shortExact_of_degreewise_shortExact S h
example (h : S.ShortExact) (n : ℤ) : S.X₃.homology n ⟶ S.X₁.homology (n-1) :=
  h.δ n (n-1) (by change (n-1)+1=n; omega)
example (h : S.ShortExact) (n : ℤ) :
    (ShortComplex.mk (homologyMap S.f n) (homologyMap S.g n)
      (by rw [← homologyMap_comp,S.zero,homologyMap_zero])).Exact := h.homology_exact₂ n
example (h : S.ShortExact) (n : ℤ) :
    (ShortComplex.mk _ _ (h.comp_δ n (n-1) (by change (n-1)+1=n; omega))).Exact :=
  h.homology_exact₃ n (n-1) (by change (n-1)+1=n; omega)
example (h : S.ShortExact) (n : ℤ) :
    (ShortComplex.mk _ _ (h.δ_comp n (n-1) (by change (n-1)+1=n; omega))).Exact :=
  h.homology_exact₁ n (n-1) (by change (n-1)+1=n; omega)
example (hS : S.ShortExact) (hT : T.ShortExact) (φ : S ⟶ T) (n : ℤ) :
    hS.δ n (n-1) (by change (n-1)+1=n; omega) ≫ homologyMap φ.τ₁ (n-1) =
      homologyMap φ.τ₃ n ≫ hT.δ n (n-1) (by change (n-1)+1=n; omega) :=
  HomologicalComplex.HomologySequence.δ_naturality φ hS hT n (n-1) _
-- Literal representative formula, matching δ[c]=[a], p b=c, i a=db.
example (h : S.ShortExact) (n : ℤ) {U : A}
    (x₃ : U ⟶ S.X₃.X n) (hx₃ : x₃ ≫ S.X₃.d n (n-1) = 0)
    (x₂ : U ⟶ S.X₂.X n) (hx₂ : x₂ ≫ S.g.f n = x₃)
    (x₁ : U ⟶ S.X₁.X (n-1)) (hx₁ : x₁ ≫ S.f.f (n-1) = x₂ ≫ S.X₂.d n (n-1)) :
    S.X₃.liftCycles x₃ (n-1) (by simp) hx₃ ≫ S.X₃.homologyπ n ≫
      h.δ n (n-1) (by change (n-1)+1=n; omega) =
    S.X₁.liftCycles x₁ (n-2) (by simp; omega) (by
        haveI := h.mono_f
        rw [← cancel_mono (S.f.f (n-2)),assoc,← S.f.comm,← assoc,hx₁,assoc,d_comp_d,comp_zero,zero_comp]) ≫
      S.X₁.homologyπ (n-1) :=
  h.δ_eq n (n-1) (by change (n-1)+1=n; omega) x₃ hx₃ x₂ hx₂ x₁ hx₁ (n-2) (by simp; omega)
-- Proposition 3.4: cochain degrees are -n, as in the source's §2.5.
open CochainComplex.mappingCone
variable (U : ShortComplex (CochainComplex A ℤ))
example (hU : U.ShortExact) : QuasiIso (descShortComplex U) := quasiIso_descShortComplex hU
example (n : ℤ) : (inr U.f).f n ≫ (descShortComplex U).f n = U.g.f n :=
  inr_f_descShortComplex_f U n
example (n : ℤ) :
    (inl U.f).v (n+1) n (by omega) ≫ (descShortComplex U).f n = 0 :=
  inl_v_descShortComplex_f U (n+1) n (by omega)

```



## Validation



Pinned Lean 4.29.1, Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6. Actual independent module compile and direct examples passed; 26 unique axiom reports (15 new module declarations and 11 standard existing declarations) standard only. Source verifier replay all 3 source records and 26 axioms. No admitted proofs, new axioms, shared changes, Git refs/index, commit or push.

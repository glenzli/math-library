# Deformation retract of an actual vector-space chain complex onto its homology

- Exact source: [books/homological-algebra/02_chain_complexes_and_chain_homotopy.md:143–147](../../../books/homological-algebra/02_chain_complexes_and_chain_homotopy.md#L143-L147), SHA256 `31129ad605a60a39ba2f7e1f09b499db02e0929a14f18d8ddf64c935b56553ff`.
- Exact answer: [books/homological-algebra/SOLUTIONS.md:73–87](../../../books/homological-algebra/SOLUTIONS.md#L73-L87), SHA256 `8dfce40eee8994e6a4a59457d8d4900173e9e80dee841cef01c78173fd41201f`.
- Fixed Git revision: `bda8991d8c2259f6c57c27e07300d730ae1b01b6`; independently audited source tree `29e2eae6b0cc2bc1bd6b5ce346b5296e054f88d6`; complete marked blocks and definitions 5–24, 59–65 byte-identical in current source.
- Context SHA256: cycle/homology definition `bcb7fe79bf1b016dd62a77ba64dd99d7886f75d72bf2fd2bbbe784db7a568362`, chain homotopy definition `4bc79eac6ebdda2c75d2b168c275ef920b22707aee2a648284fcdad5dc017a7d`.

## Mathematical scope

精确原题143–147、题解73–87及循环同调定义5–24、真实同伦定义59–65在固定HEAD、独立数学审核R01树29e2eae6b0cc2bc1bd6b5ce346b5296e054f88d6与当前工作树逐字一致。整个证明直接使用 pinned Mathlib，不依赖其他仓库新模块。Z 是实际微分线性核；B 是真实短复形进入循环的实际微分像。Complements 的数据精确指定每次 Z 的补空间 U 及 Z 内 B 的补空间 L，不额外假设同伦等价或同调消失；chooseComplements 直接用域上线性补空间存在。zProj/uProj/bProj/lProj 是实际线性投影，split_first/second 核验两层向量分解。boundary 是实际微分限制到真实边界，boundary_zero_iff 的核正是 Z；outgoingComplement 用真正线性双射证明 d|Uₙ₊₁≅Bₙ，证明确认所选择任意 U 而非另选分解，outgoingComplement_apply 及 split 核对实际微分和分解坐标。complementComplex 是真实零微分复形 L；inclusion 与 projection 的链条件分别由 L 为循环及 p 消去 B 得证，inclusion_projection 是严格恒等。hStep 是在真实 B 分量取 d|U 的逆，在 L、U 分量零；hStep_on_boundary/L_zero/U_zero 逐字核验，dhStep 和 hdStep 分别核对两个实际复合为边界投影及 U 投影，hComponent 真同伦形状之外为零。contractionIdentity 是实际每次的 1=dh+hd+ip，不借同伦存在性为假设；contraction 与 complementEquivalence 构造真实 Homotopy/ HomotopyEquiv。complementHomologyIso 通过 Mathlib 真实同调的核商模型和指定 B 的线性补空间商同构，逐次将真实 C.homology n 与 L_n 同构；homologyComplex 是由真正同调对象组成的零微分复形，actualHomologyIso 与 homologyEquivalence 用这组实际链同构和显式同伦等价给出题目所求。构造适用于所有整数次链复形的任意域上向量空间，无需额外有限维或有界条件，因此涵盖原题。没有把先前 PID 的无环可缩定理重复登记；这里保留一般非零同调并构造明确两层任意补空间数据。仅计一项完整配对练习。

## Verification

All 47 named Lean declarations (including the complement structure and its four projection names) compiled with pinned Lean 4.29.1 and Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6. Actual axiom reports: no axioms outside propext, Classical.choice, Quot.sound. No placeholders. Only this module and two source records are owned. No shared files, commit, or push.

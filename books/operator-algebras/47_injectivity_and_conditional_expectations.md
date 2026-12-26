# 第四十七章　怎样用条件期望刻画内射算子代数

从一个算子代数退回到子代数时，最自然的映射应当固定子代数中的元素，并在两侧乘入这些元素后仍可交换计算次序。这样的映射不只是范数空间的投影，也反映了算子系统的延拓问题。本章证明含幺完全正投影何时自动具有双模性质，再用它刻画哪些目标代数享有一般的完全正延拓。

## 47.1　含幺完全正投影自动保留子代数两侧

设 $\mathcal N\subseteq\mathcal A$ 是含同一单位的闭星子代数。称 $E:\mathcal A\to\mathcal N$ 为条件期望，若它含幺、完全正、固定 $\mathcal N$ 中的每个元素，并满足
$$
E(bac)=bE(a)c
\qquad(a\in\mathcal A,\ b,c\in\mathcal N).
\tag{47.1}
$$
这条等式称为 $\mathcal N$-双模性质。由于 $E$ 固定值域，作为 $\mathcal A$ 上的映射它必满足 $E^2=E$。

**命题 47.1（值域是子代数时的双模性质）。** 若 $E:\mathcal A\to\mathcal A$ 含幺、完全正且 $E^2=E$，并且值域 $\mathcal N$ 是一个闭星子代数，则把 $E$ 看成取值于 $\mathcal N$ 的映射就是条件期望。

**证明。** 因为 $E^2=E$，$E$ 在 $\mathcal N$ 上是恒等。对 $b\in\mathcal N$，$b^*b$、$bb^*$ 仍在 $\mathcal N$，故
$$
E(b^*b)=b^*b=E(b)^*E(b),\qquad
E(bb^*)=bb^*=E(b)E(b)^* .
$$
在[第四十四章](44_stinespring_dilation_and_multiplicative_domain.md)的乘法域判据中，通过忠实等距表示把目标 $\mathcal A$ 嵌入 $\mathcal B(H)$；等式可在具体表示中检验，所得等式也可由单射性送回原代数。因此 $E(ba)=bE(a)$、$E(ac)=E(a)c$，二次使用得到 (47.1)。由于 $M_n(\mathcal N)$ 内部的正序与从 $M_n(\mathcal A)$ 继承的正序相同（对正元取在零点消失的平方根函数），$E$ 以 $\mathcal N$ 为值域时仍然完全正，故结论成立。

前提不能删去值域对乘法的封闭性。例如，令
$$
E(a)=\operatorname{diag}\bigl(a_{11},a_{22},(a_{11}+a_{22})/2\bigr),\qquad a\in M_3(\mathbb C).
$$
每个坐标是向量泛函或其凸组合。它们完全正，因为对正块矩阵用对应向量作对角压缩就得到正标量矩阵。将三个坐标排成对角阵后，各矩阵阶数的正性按三个分量分别成立，所以 $E$ 完全正。它含幺且投影性来自前两个坐标不变；但 $\operatorname{diag}(1,0,1/2)$ 在其值域中，平方 $\operatorname{diag}(1,0,1/4)$ 却不在其中。

## 47.2　内射性可从一个忠实表示里读出

**定义 47.2（算子系统意义的内射）。** 一个非零含幺 $C^*$ 代数 $\mathcal N$ 称为内射的，若每当 $\mathcal S\subseteq\mathcal T$ 是同一个含幺 $C^*$ 代数中的算子系统，任意含幺完全正映射 $\mathcal S\to\mathcal N$ 都有含幺完全正延拓 $\mathcal T\to\mathcal N$。这里的正性都在各阶矩阵上检验；内射性不是某张具体映射的单射性。

**定理 47.3（期望判定内射性）。** 对非零含幺 $C^*$ 代数 $\mathcal N$，以下条件等价：

1. $\mathcal N$ 内射。
2. 在某个忠实含幺等距表示 $\iota:\mathcal N\to\mathcal B(K)$ 中，存在条件期望 $\mathcal B(K)\to\iota(\mathcal N)$。
3. 在每个这样的表示中，都存在上述条件期望。

**证明。** 若 1 成立，把 $\iota(\mathcal N)\subseteq\mathcal B(K)$ 视为两个算子系统，并延拓 $\iota^{-1}:\iota(\mathcal N)\to\mathcal N$。这是含幺星同构，因而完全正；记其含幺完全正延拓为 $Q$。则 $\iota Q$ 在 $\iota(\mathcal N)$ 上恒等且以之为值域，故是含幺完全正投影，命题 47.1 给条件期望。此构造适用于任何指定的忠实含幺等距表示，所以 3 成立。由[第三十七章](37_abstract_cstar_positivity_and_gelfand_naimark.md)至少有一个这样的表示，故 3 蕴含 2。

若有 2，设 $\Phi:\mathcal S\to\mathcal N$ 含幺且完全正。与 $\iota$ 复合后，以[第四十六章](46_operator_systems_and_arveson_extension.md)的 Arveson 延拓给 $\mathcal T$ 所在的含幺 $C^*$ 代数上一张 $\mathcal B(K)$ 值的延拓。把它限制到 $\mathcal T$，先施以给定条件期望，再用 $\iota^{-1}$ 识别目标，即得到取值于 $\mathcal N$ 的含幺完全正映射。它在 $\mathcal S$ 上仍等于 $\Phi$，因为条件期望固定已有像。这就是 1。

**推论 47.4（有界算子代数及其直积）。** $\mathcal B(H)$ 在 $H\ne0$ 时内射。若 $(H_j)_{j\in J}$ 是非空族的非零 Hilbert 空间，则所有有界族 $(T_j)_{j\in J}$ 组成的上确界范数直积 $\prod_{j\in J}\mathcal B(H_j)$ 也内射。

**证明。** 对 $\mathcal B(H)$，直接用定理 46.5 延至算子系统所在的含幺 $C^*$ 代数再限制。对直积，先逐坐标取含幺完全正延拓。每个坐标延拓在整个含幺代数上具有不超过一的范数（从定理 44.2），因此任何固定输入得到一个有界族。原算子系统上的每个坐标都被保留，故合在一起给所需延拓。直积某个矩阵元为正恰等价于每个坐标矩阵元为正：必要性由投影到坐标，充分性由逐坐标正平方根组成有界族，范数由统一上界控制。因此合起来仍完全正。

## 47.3　对角期望可以逐坐标确定

设 $\mathcal D\subset\mathcal B(\ell^2(J))$ 是标准正交基下的有界对角算子代数，$J$ 非空。定义 $E(T)$ 在第 $j$ 坐标的值为 $\langle e_j,T e_j\rangle$。这些值有公共上界 $\|T\|$。每个坐标映射是到标量的向量态，完全正；由直积的矩阵正序，$E$ 是含幺完全正映射。它固定 $\mathcal D$，所以由命题 47.1 是条件期望。进一步，若 $F$ 也是到同一个 $\mathcal D$ 的条件期望，记 $p_j$ 为单坐标投影，则
$$
p_j F(T)p_j=F(p_jTp_j)=\langle e_j,T e_j\rangle p_j.
$$
由于对角算子完全由坐标确定，$F=E$。这给出一个不要求 Hilbert 空间可分的例子，也由定理 47.3 说明 $\mathcal D$ 内射。

## 习题

[查看本章题解](SOLUTIONS.md#第四十七章)

<div data-mb-exercise="ch47-ex01">

**练习 47.1（一个值域不闭于乘法的投影族）。** 对 $0\le t\le1$，令 $E_t(a)=\operatorname{diag}(a_{11},a_{22},ta_{11}+(1-t)a_{22})$，$a\in M_3(\mathbb C)$。证明这些映射都含幺、完全正且幂等；找出值域是子代数的所有 $t$。对其余 $t$，在值域中用 $x\cdot y=E_t(xy)$ 定义乘法，证明按前两个坐标与 $\mathbb C^2$ 的通常乘法对应。

</div>

<div data-mb-exercise="ch47-ex02">

**练习 47.2（分块对角期望的唯一性）。** 在 $\mathcal B(H)$ 中，设 $P_1,\ldots,P_r$ 为两两正交的投影，和为 $I_H$，$r\ge1$。设 $\mathcal N=\{\sum_{j=1}^r P_jTP_j:T\in\mathcal B(H)\}$。证明 $T\mapsto\sum_jP_jTP_j$ 是到 $\mathcal N$ 的唯一条件期望，且由此推出 $\mathcal N$ 内射。

</div>

<div data-mb-exercise="ch47-ex03">

**练习 47.3（嵌套期望的复合与信息逐层保留）。** 若 $\mathcal M\subseteq\mathcal N\subseteq\mathcal A$ 是共享单位的闭星子代数，$E:\mathcal A\to\mathcal N$、$F:\mathcal N\to\mathcal M$ 都是条件期望，证明 $F\circ E$ 是到 $\mathcal M$ 的条件期望。若 $E$、$F$ 都忠实（这里指对正元 $a$，像为零即可推出 $a=0$），证明合成也忠实。

</div>

<div data-mb-exercise="ch47-ex04">

**练习 47.4（有限群平均给出期望）。** 设有限群 $G$ 通过含幺星自同构 $\alpha_g$ 作用在 $\mathcal A$ 上。证明 $E(a)=|G|^{-1}\sum_{g\in G}\alpha_g(a)$ 是到固定点代数的条件期望，并证明它忠实。说明为何忠实性只需看求和中的单位群元一项。

</div>

<div data-mb-exercise="ch47-ex05">

**练习 47.5（条件期望未必保递增上确界）。** 在 $\ell^\infty(\mathbb N)$ 中令 $q$ 为模 $c_0$ 的商映射，取 $\ell^\infty/c_0$ 上任意一个态 $\omega$，定义 $E(x)=\omega(q(x))1$。证明这是到常数序列子代数的条件期望，但不保持有界递增正元列的上确界；用前 $n$ 个坐标的指示序列给出反例。

</div>

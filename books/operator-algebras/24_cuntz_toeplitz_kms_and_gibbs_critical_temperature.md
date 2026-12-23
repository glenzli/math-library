# 第二十四章　词空间的 Gibbs 态与 Cuntz 的临界逆温

一台只能增加一个字母的算子，会把词空间里的能量升高一层。若每层长度多一，能量权少一个 $e^{-\beta}$，但是状态数会多 $d$ 倍，哪一个效应占上风决定能否正规化 Gibbs 权重。更微妙的是，在临界点上这些权重不能再给词空间一个可求迹的密度，却仍能限制到一份良定义的算子代数态。为了把这两句话分开，本章先以解析元写出 KMS 条件，再用它算每个词单项式的精确期望，检验临界态在哪一个商上生存。

## 24.1　一个解析时间平移怎样读出词权

在 $\mathcal E_d$ 或 $\mathcal O_d$ 中用 $V_i$ 统称 $L_i$ 或 $S_i$，限定 $d\ge2$。沿用[规范圆周作用](22_cuntz_gauge_core_and_equivariant_uniqueness.md)，定义周期动力学 $\alpha_t(V_i)=e^{it}V_i$。在 Fock 词空间，这正是由长度算子 $N e_\mu=|\mu|e_\mu$ 的酉共轭 $A\mapsto e^{itN} A e^{-itN}$ 实现的；这一动作保紧算子，在商上也良定义。称 $a$ 是**整解析元**，若 $t\mapsto\alpha_t(a)$ 可延拓成复平面上的范数全纯函数，写其值为 $\alpha_z(a)$。采用如下 KMS 号法：一个态 $\omega$ 是逆温 $\beta$ 的 KMS 态，若对任意整解析元 $a,b$，
$$
\omega(ab)=\omega(b\alpha_{i\beta}(a)).
$$
例如 $V_\mu V_\nu^*$ 是整解析元，度数是整数 $k=|\mu|-|\nu|$；它在 $i\beta$ 的解析平移正好乘 $e^{-\beta k}$。

**引理 24.1（只查词多项式即足够）。** 对这里的周期作用，若态的 KMS 恒等式对两个有限词组合成立，则对全部整解析元成立。

**证明。** 令 $E_k(a)=(2\pi)^{-1}\int_0^{2\pi}e^{-ikt}\alpha_t(a)\,dt$。它是范数不超过一的投影到度数 $k$ 的子空间，因此可将任意元素的词多项式逼近投影过去，得到每个 $E_k(a)$ 的同度逼近。对于解析 $a$，先对实参数验证，再由全纯唯一性延拓，得 $E_k(\alpha_z(a))=e^{ikz}E_k(a)$。用同度逼近及 $\alpha_{i\beta}$ 在固定度数上只乘一个常数，KMS 等式先延到有限个度空间的和。再取 Fejér 和
$$
F_n(a)=\sum_{|k|\le n}\left(1-\frac{|k|}{n+1}\right)E_k(a).
$$
Fejér 核是圆周上的正近似恒等核，由 $\alpha_t$ 的范数连续性，$F_n(a)\to a$。同样 $F_n(b)\to b$，且 $\alpha_{i\beta}(F_n(a))=F_n(\alpha_{i\beta}(a))\to\alpha_{i\beta}(a)$。将两端在范数中取极限即得。$\square$

**命题 24.2（必要条件与唯一的候选值）。** 对 $\mathcal E_d$，KMS 态要求 $\beta\ge\log d$；对 $\mathcal O_d$ 要求 $\beta=\log d$。只要存在，其词单项式期望必为
$$
\omega(V_\mu V_\nu^*)=\delta_{\mu\nu}e^{-\beta|\mu|}.
$$

**证明。** 在 KMS 等式中取 $a=V_i,b=V_i^*$，由于 $V_i^*V_i=1$，有 $\omega(V_iV_i^*)=e^{-\beta}$。Toeplitz 情形这些值域投影的和不超过单位，所以 $d e^{-\beta}\le1$；Cuntz 情形和就是单位，必须取等号。两种情形都有 $\beta>0$。若词长不等，取 $b=1$ 和这个非零度的 $a$，等式迫使 $\omega(a)=e^{-\beta k}\omega(a)$，故值为零。若等长，取 $a=V_\mu,b=V_\nu^*$，这次 $V_\nu^*V_\mu=\delta_{\mu\nu}1$，即得公式。词多项式稠密，因此没有第二个候选态。$\square$

## 24.2　先构造迹类密度，再取不可由密度表示的极限

**定理 24.3（规范动力学的 KMS 分类）。** Toeplitz–Cuntz 代数 $\mathcal E_d$ 在且仅在 $\beta\ge\log d$ 有 KMS 态，每个允许的 $\beta$ 恰有一个。$\beta>\log d$ 时是 Fock 词空间的 Gibbs 态。临界态恰好通过紧算子理想的商下降，是 $\mathcal O_d$ 上唯一的 KMS 态（临界外没有）。

**证明。** 设 $\beta>\log d$，令 $q=d e^{-\beta}<1$。由于长度 $n$ 有 $d^n$ 个词，
$$
Z_\beta=\operatorname{Tr}(e^{-\beta N})=\sum_{n\ge0}q^n=(1-q)^{-1}.
$$
因此 $\rho_\beta=Z_\beta^{-1}e^{-\beta N}$ 是正迹一的迹类算子，$\omega_\beta(a)=\operatorname{Tr}(\rho_\beta a)$ 为态。对度数 $k$ 的词单项式 $a$，在词基逐项比较得 $\rho_\beta a=e^{-\beta k}a\rho_\beta$；迹类与有界算子乘积的迹可循环挪动，所以
$$
\operatorname{Tr}(\rho_\beta ab)
=e^{-\beta k}\operatorname{Tr}(a\rho_\beta b)
=e^{-\beta k}\operatorname{Tr}(\rho_\beta ba),
$$
正是 KMS 恒等式。线性延拓并用引理 24.1 证明该态满足全部条件。

当 $\beta\downarrow\log d$，命题 24.2 保证所有词多项式的期望都有极限。这些态一致有界（范数一），故可从稠密词代数延拓到整个 $\mathcal E_d$ 上的态：对任意元素先用多项式逼近，近似误差在所有 $\beta$ 上都由同一范数控制；取极限保单位与正性。有限词组合的解析时间平移仅含有限个指数函数，所以 KMS 等式也能同时传到临界点，再用引理 24.1。临界时 $Z_\beta$ 的级数发散，故这里没有把 $e^{-\beta N}$ 除以一个有限的迹。

令 $P_\varnothing=1-\sum_i L_i L_i^*$ 为真空投影。[第二十一章](21_fock_row_isometries_and_cuntz_toeplitz_quotient.md)说明 $L_\mu P_\varnothing L_\nu^*$ 是紧算子的矩阵单位。由词期望公式，
$$
\omega_\beta(L_\mu P_\varnothing L_\nu^*)
=\delta_{\mu\nu}e^{-\beta|\mu|}(1-d e^{-\beta}).
$$
临界时这些值全为零，故态在紧理想上消失并通过商下降。商上的 KMS 条件可在词多项式上检验，因为商映射与 $\alpha_t$ 交换，并保留同一词度的解析时间平移。非临界的允许温度有 $\omega_\beta(P_\varnothing)=1-q>0$，所以不能下降。命题 24.2 已排除其他情形。$\square$

临界 Cuntz 态还可写成 $\tau\circ E$，其中 $\tau$ 是固定点核的归一化矩阵迹：每一层的迹在相邻层嵌入下相容，延拓后对长 $n$ 的同长度词项给出 $d^{-n}\delta_{\mu\nu}$。这是同一个公式在 UHF 核上的解释。更一般有限图的情形可参见 [an Huef、Laca、Raeburn 与 Sims, *KMS states on the C\*-algebras of finite graphs*](https://arxiv.org/abs/1205.2194)；本章只计算取一个顶点和 $d$ 个回路所得的词代数。

## 24.3　固定前缀和固定一整层是两种不同的事件

在允许的严格超临界范围，$L_\mu L_\mu^*$ 投影到所有以 $\mu$ 起头的词，期望为 $e^{-\beta|\mu|}$。而 $L_\mu P_\varnothing L_\mu^*$ 只投到一个词，期望少一个因子 $1-q$。令 $P_n$ 投影到长度恰为 $n$ 的词张成的子空间，则
$$
\omega_\beta(P_n)=(1-q)q^n,\qquad
\sum_{n\ge0}n\,\omega_\beta(P_n)=\frac{q}{1-q}.
$$
第一式将相同长度的 $d^n$ 个词分别计数，第二式为几何级数的导数。趋近临界时，每个有界长度范围的总概率趋零，平均词长发散；但一个给定前缀的概率却仍趋向正数 $d^{-|\mu|}$。这正是态在紧理想上消失而在 Cuntz 商上留下信息的具体表现，并不意味着临界态把单位送到零。

## 习题

<div data-mb-exercise="ch24-ex01">

**练习 24.1。** 取 $d=3$、$\beta=\log5$。计算 $\mathcal E_3$ 的 KMS 态在 $P_\varnothing$、$L_2L_2^*$ 与 $L_{12}L_{12}^*$ 上的值，并判断这个逆温下 $\mathcal O_3$ 是否有 KMS 态。

</div>

<div data-mb-exercise="ch24-ex02">

**练习 24.2。** 在 $\mathcal E_2$，证明 $L_{12}L_{21}^*$ 在任一 KMS 态上的期望为零。构造一个规范不变态使该单项式的期望非零，以区分不变性和 KMS 条件。

</div>

<div data-mb-exercise="ch24-ex03">

**练习 24.3。** 在 $d=2,\beta=\log4$ 的 Gibbs 态中，分别求给定前缀 $121$、词恰好等于 $121$、词长恰等于三的概率。

</div>

<div data-mb-exercise="ch24-ex04">

**练习 24.4。** 对 $\mathcal E_3$ 的 Gibbs 态，若真空概率为 $1/3$，求 $\beta$、平均词长度及长度不小于四的概率，并说明为什么这个态不能通过 Cuntz 商下降。

</div>

<div data-mb-exercise="ch24-ex05">

**练习 24.5。** 令 $R_n$ 是长度不超过 $n$ 的词所张成的投影。若 $K$ 为紧算子且 $K=R_n K R_n$，证明 $|\omega_\beta(K)|\le\|K\|(1-q^{n+1})$，其中 $q=d e^{-\beta}<1$。用有限秩逼近把趋近临界时的零极限推广到任意紧算子，并给出一个临界极限不为零的投影。

</div>

[查看本章习题解答](SOLUTIONS.md#第二十四章)

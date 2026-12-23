# 第二十四章　怎样让射影空间上的局部截面延伸出去

在标准射影图中，一个截面可以含有只在这一张图可逆的坐标作分母。把它乘上分母的足够高次幂，能不能在整个射影空间上定义？先对一般相干层证明可以，再用有限套这样的截面替它选生成元。得到的扭层表示使上一章的上同调计算不再只适用于线丛。最后比较两个不必相同的阈值：截面何时足以生成整层，高阶上同调又何时已经消失。

## 24.1　先清分母，再校对图与图的差

设 $k$ 为域，$S=k[T_0,\ldots,T_r]$，$X=\mathbf P_k^r$，$U_i=D_+(T_i)$，$r\ge1$。相干层 $\mathcal F$ 在诺特仿射图上来自有限模；其核、像、余核仍相干，因为诺特环上有限模的子模有限。写 $\mathcal F(d)=\mathcal F\otimes\mathcal O_X(d)$；扭转是正合的，因为扭层在每张图上自由且秩一。每个 $T_i$ 是 $\mathcal O_X(1)$ 的全局截面，$T_i^m$ 在 $U_i$ 上是 $\mathcal O_X(m)$ 的框架。

**引理 24.1（带次数的延伸）。** 设 $s\in\Gamma(U_i,\mathcal F)$。存在整数 $m_0\ge0$，使每个 $m\ge m_0$ 都有 $\mathcal F(m)$ 的全局截面，其在 $U_i$ 上等于 $s\otimes T_i^m$。

**证明。** 在 $U_j$ 上，交集 $U_i\cap U_j$ 是由 $u_j=T_i/T_j$ 给出的主开。设 $M_j=\Gamma(U_j,\mathcal F)$；限制到交集上的截面属于 $(M_j)_{u_j}$。写 $s|_{U_i\cap U_j}=a_j/u_j^{m_j}$，其中 $a_j\in M_j$、$m_j\ge0$。取 $m\ge\max_jm_j$；于是 $U_j$ 上的
$$
s_j=\bigl(u_j^{m-m_j}a_j\bigr)\otimes T_j^m
$$
限制到 $U_i\cap U_j$ 时正是 $s\otimes T_i^m$。特别可在 $U_i$ 上直接取这个表达。

$s_j$ 与 $s_\ell$ 在 $U_j\cap U_\ell$ 上的差，不必已经为零；只知道在进一步交 $U_i$ 后为零。以 $T_j^m$ 为框架，该差是仿射交集的模中一个元素，局部化于 $u_j$ 后为零。按局部化的定义，某次幂 $u_j^N$ 杀掉它。乘上 $T_i^N$ 恰是把差的系数乘以 $u_j^N$ 后改用 $T_j^{m+N}$。图对有限，可选同一个足够大的 $N$，于是所有修正后的局部截面都相容并粘合。更高次数再乘 $T_i$ 的幂即可。这个第二步不能从第一步省掉：若 $\mathcal F$ 有被坐标幂杀死的截面，限制到主开并不总是单射。$\square$

**推论 24.2（有限扭层表示）。** 存在有限的 $a_\alpha\ge0$ 和满射 $\bigoplus_\alpha\mathcal O_X(-a_\alpha)\to\mathcal F$。其核也有这样的满射，因而 $\mathcal F$ 是两个有限扭层直和之间某个映射的余核。此外，$\mathcal F(d)$ 对所有充分大的 $d$ 由其全局截面生成。

**证明。** 在每张图选有限生成元，对每一项应用引理。一个扩展到 $\mathcal F(a_\alpha)$ 的截面等价于映射 $\mathcal O_X(-a_\alpha)\to\mathcal F$；用相应的图上框架书写，该映射在那里正给原生成元。合在一起就在每张图上满射。用同样方法处理相干核，得有限表示。如果 $d$ 不小于所有 $a_\alpha$，对从 $U_i$ 得到的截面再乘 $T_i^{d-a_\alpha}$，就把所有生成元搬到同一个 $\mathcal F(d)$，且每个在原图上仍给原生成元。故这些全局截面的像生成该层。若 $\mathcal F=0$，空集已足以生成。$\square$

## 24.2　有限次提升到更高一阶

**定理 24.3（相干上同调有限性及 Serre 消没）。** 对任意相干 $\mathcal F$、整数 $d$ 和 $q\ge0$，$H^q(X,\mathcal F(d))$ 是有限维 $k$-向量空间。对固定 $\mathcal F$，存在一个 $d_0$，使 $d\ge d_0$ 时所有 $q>0$ 的群 $H^q(X,\mathcal F(d))$ 为零。

**证明。** 标准仿射覆盖的各重交都仿射，拟凝聚层可以用它的 Čech 复形计算上同调（[Stacks Project, Tag 01XD](https://stacks.math.columbia.edu/tag/01XD)）。采用交错复形时只有 $r+1$ 个指标，故 $q>r$ 的群已经全部为零。这给出降阶归纳的起点。

取推论 24.2 的满射及核，记为 $0\to\mathcal K\to\mathcal E\to\mathcal F\to0$，其中 $\mathcal E$ 为有限扭层直和。扭转后用长正合列的片段
$$
H^q(X,\mathcal E(d))\longrightarrow H^q(X,\mathcal F(d))
   \longrightarrow H^{q+1}(X,\mathcal K(d)).
\tag{24.1}
$$
对有限性，按 $q=r,r-1,\ldots,0$ 归纳，并在每个 $q$ 同时处理所有相干层和全部 $d$。左边根据第二十三章已知有限，右边对相干层 $\mathcal K$ 使用归纳假设。中间群是某个右边子空间被某个左边商空间扩张，也有限维。

对消没从 $q=r$ 到 $q=1$ 作另一个归纳。因为 $\mathcal E$ 只含有限个扭层，对大 $d$ 左边为零；右边也在大 $d$ 时为零，所需界可以依赖 $\mathcal K$。于是 (24.1) 给当前 $q$ 的消没，最后在有限个 $q$ 中取阈值的最大值即可。证明不假定有限的扭层分辨率，也没有把 $H^0$ 纳入消没。$\square$

若 $Y\hookrightarrow X$ 是闭子概形，定义 $\mathcal O_Y(d)$ 为 $\mathcal O_X(d)$ 的限制，并以 $\mathcal G(d)=\mathcal G\otimes\mathcal O_Y(d)$ 记相应扭转。一个相干层 $\mathcal G$ 在 $Y$ 的标准图上来自商环的有限模；将该模看作 $U_i$ 坐标环上的模就是推前 $i_*\mathcal G$，仍相干。各重交上的截面相同，扭转也使用相同框架，故 $H^q(Y,\mathcal G(d))=H^q(X,(i_*\mathcal G)(d))$。这样有限性和消没也适用于固定了射影嵌入的 $Y$。$r=0$ 时射影空间就是仿射点，结论由有限维向量空间及仿射上同调直接得到。关于更一般的诺特底环，参见 [Stacks Project, Tag 01YR](https://stacks.math.columbia.edu/tag/01YR)。

## 24.3　消没与全局生成不必同一时刻发生

在 $\mathbf P_k^2$ 令 $\mathcal F=\Omega^1_X(1)$。第二十二章的 Euler 正合列扭转后给
$$
0\to \Omega^1_X(1+d)\to\mathcal O_X(d)^{\oplus3}
  \xrightarrow{(T_0,T_1,T_2)}\mathcal O_X(d+1)\to0 .
$$
当 $d\ge0$ 时，次数为 $d+1$ 的每个单项式都可提出某个 $T_i$，故全局截面的右箭头满射；两个线丛的高阶上同调也都为零。于是 $\mathcal F(d)$ 在 $d\ge0$ 时没有高阶上同调。但 $d=0$ 时全局截面箭头是 $k^3\to S_1$ 的同构，$\mathcal F$ 没有任何非零全局截面，无法生成其秩二纤维。到 $d=1$，三个全局列向量 $T_j e_i-T_i e_j$（$i<j$，$e_i$ 为列的单位向量）在核中。在 $U_\ell$ 除以框架 $T_\ell$ 后，其中涉及 $\ell$ 的两项就给核的局部基（允许调整符号），因而 $\mathcal F(1)$ 全局生成。这里消没比全局生成早了一阶。

## 习题

[查看本章题解](SOLUTIONS.md#第二十四章)

<div data-mb-exercise="ch24-ex01">

**练习 24.1。** 在 $\mathbf P^2_k$ 的 $U_0$ 上，以 $T_0^{-2}$ 为 $\mathcal O_X(-2)$ 的框架。给定局部系数 $1+(T_1/T_0)^2+(T_2/T_0)^3$，求使该截面乘 $T_0^m$ 后可延伸到 $\mathcal O_X(m-2)$ 的最小非负整数 $m$，并写出最小次数的延伸。

</div>

<div data-mb-exercise="ch24-ex02">

**练习 24.2。** 在 $\mathbf P_k^2$ 令 $\mathcal F$ 为二重直线 $T_0^2=0$ 的结构层推前。证明其全局截面 $1$ 在 $U_0$ 上为零，但在整个空间上乘 $T_0$ 后仍非零；求使它为零的最小乘方。指出引理 24.1 的哪一步用到这类现象。

</div>

<div data-mb-exercise="ch24-ex03">

**练习 24.3。** 对 $\mathbf P_k^2$ 上 $\mathcal F=\mathcal O_X(-a)\oplus\mathcal O_X(b)$，其中 $a,b\ge1$，分别求全局生成和全部正次上同调消没所允许的所有扭数 $d\in\mathbb Z$。证明两个阈值都是精确的。

</div>

<div data-mb-exercise="ch24-ex04">

**练习 24.4。** $\mathcal I_Z$ 是点 $Z=[1:0:0]$ 在 $\mathbf P_k^2$ 的理想层。对每个整数 $d$ 求 $H^1(X,\mathcal I_Z(d))$；再求 $\mathcal I_Z(d)$ 全局生成的最小扭数。

</div>

<div data-mb-exercise="ch24-ex05">

**练习 24.5。** 在 $\mathbf P_k^1$ 上取满射 $\mathcal O_X(-1)^{\oplus2}\xrightarrow{(T_0,T_1)}\mathcal O_X$。写出核的线丛及其显式嵌入。将正合列扭转 $d=0,1$ 后比较全局截面的满射性，并在长正合列中定位两次不同的原因。

</div>

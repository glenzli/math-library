# 第二十七章　位移的两个缺陷怎样进入 K 理论的六项列

单边位移本身不是酉算子，但把紧算子忽略之后，其圆周符号却是酉的。这里失去的信息不是抽象的：它恰是一维值域余缺。六项正合列将这种现象推广到任意算子代数扩张。本章先写出如何用实际的两个缺陷投影计算边界，再用这条边界算尽 Toeplitz 代数的两个 K 群，让下一章的交叉积计算有一个可直接比较的模型。

## 27.1　扩张的短正合列为什么得到两个边界箭头

对含幺复 $C^*$ 代数 $D$，$K_0(D)$ 用矩阵代数中的稳定投影类作 Grothendieck 群，$K_1(D)$ 用稳定酉矩阵的路径连通分支。无单位的理想 $J$ 先加单位为 $J^+$，再取标量商映射 $J^+\to\mathbb C$ 在 K 群上的核。因而 $J$ 中投影给 $K_0(J)$ 的类；单位加上 $J$ 中的元素若为酉，也给 $K_1(J)$ 的类。矩阵稳定化不会改变 K 群。

**外部输入（算子 K 理论的六项正合列）。** 对扩张
$$
0\longrightarrow J\xrightarrow{i}D\xrightarrow{q}Q\longrightarrow0
$$
有循环正合列
$$
K_0(J)\xrightarrow{i_*}K_0(D)\xrightarrow{q_*}K_0(Q)
 \xrightarrow{\partial_0}K_1(J)\xrightarrow{i_*}K_1(D)
 \xrightarrow{q_*}K_1(Q)\xrightarrow{\partial_1}K_0(J).
$$
$\partial_1$ 的像和第一个 $i_*$ 的核相等，所以这一行确实首尾相接。本章不证明 Bott 周期性及整个六项列，只使用它和标准边界构造；见 [Bruce Blackadar, K-Theory for Operator Algebras, §§8.3、9.3](https://bruceblackadar.com/Mathematics/book6.pdf)。

若 $p$ 是 $Q$ 的矩阵投影，取一个自伴提升 $h$（任意提升再取自伴部分即可），则 $\partial_0[p]$ 可由 $\exp(2\pi i h)$ 表示。它在商中变成 $\exp(2\pi i p)=1$，故确实落在理想的加幺中。两个自伴提升之间的直线段在商中保持同一投影，给同一个酉同伦类。若有投影提升，就可直接取它，指数类为零。对投影差按线性延拓。

## 27.2　从部分等距提升精确读出指标的符号

**命题 27.1（缺陷公式）。** 设 $D,Q$ 含幺，$q$ 保幺。若酉矩阵 $u$ 有部分等距提升 $v$，且 $v^*v$、$vv^*$ 在相同的矩阵代数中为投影，则
$$
\partial_1[u]=[1-v^*v]-[1-vv^*]\quad\text{于 }K_0(J).
\tag{27.1}
$$
我们选用「初始空间的缺陷减去值域的缺陷」的指标符号。

**证明。** 两个缺陷都在矩阵理想中，因为 $q(v)=u$ 是酉。标准指标边界可用如下构造：将 $\operatorname{diag}(u,u^*)$ 提升为单位矩阵大小两倍的酉，把 $\operatorname{diag}(1,0)$ 共轭过去，再减去原投影类。这两个投影在商中的像相同，按下面的具体构造，它们都在理想的加幺矩阵代数中。取
$$
W=\begin{pmatrix}
v&1-vv^*\\
1-v^*v&-v^*
\end{pmatrix}.
$$
令 $P=1-v^*v$、$Q_v=1-vv^*$。由 $vP=Q_vv=0$，把 $W$ 和 $W^*$ 相乘得到两个恒等矩阵，故 $W$ 为酉。其商为 $\operatorname{diag}(u,-u^*)$，右乘 $\operatorname{diag}(1,-1)$ 即提升所需酉，且不改变对原投影的共轭结果。直接算得
$$
W\begin{pmatrix}1&0\\0&0\end{pmatrix}W^*
=\begin{pmatrix}1-Q_v&0\\0&P\end{pmatrix}.
$$
所以相对投影类为 $[1-Q_v]+[P]-[1]=[P]-[Q_v]$，得证。$\square$

这个公式指定的是在存在部分等距提升时的可算表示，不是声称任意商酉总有部分等距提升。对由部分等距 Fredholm 算子得到的扩张，两个投影正是核及值域的正交余空间；所以这条边界重现第二十章的指标。

## 27.3　Toeplitz 的两个 K 群

取第十九章的单边位移 $S$、真空投影 $P_0=1-SS^*$ 与扩张
$$
0\longrightarrow\mathcal K\longrightarrow\mathcal T\xrightarrow{\sigma}C(\mathbb T)\longrightarrow0 .
$$
这里 $K_0(\mathcal K)=\mathbb Z\cdot[P_0]$、$K_1(\mathcal K)=0$：$\mathcal K$ 是有限矩阵角的范数闭并，K 理论连续性和矩阵代数计算给出按秩计数及零的 $K_1$。另一方面，$K_0(C(\mathbb T))=\mathbb Z\cdot[1]$，因为复向量丛在剪开的区间上平凡，两个端点的黏合矩阵可由复可逆群的连通性消去。$K_1(C(\mathbb T))=\mathbb Z\cdot[z]$，其中 $z$ 表示坐标函数的类。具体地，矩阵酉环路的行列式给绕数；将行列式因子分离后，余下的环路在 $\mathrm{SU}(n)$ 中，而 $\mathrm{SU}(n)$ 单连通（由 $\mathrm{SU}(2)\cong S^3$ 和 $\mathrm{SU}(n-1)\to\mathrm{SU}(n)\to S^{2n-1}$ 归纳），故行列式绕数确实完全分类。

**推论 27.2。** $\partial_1[z]=-[P_0]$，且 $K_0(\mathcal T)=\mathbb Z\cdot[1]$、$K_1(\mathcal T)=0$。

**证明。** $S$ 正是 $z$ 的等距提升，初始缺陷为零，值域缺陷为 $P_0$，于是式 (27.1) 给负一生成元。因右边界是同构，$\operatorname{im}(K_1(\mathcal T)\to K_1(C(\mathbb T)))=0$；其核也为零，因为前一项 $K_1(\mathcal K)=0$，故 $K_1(\mathcal T)=0$。又因边界满射，$K_0(\mathcal K)\to K_0(\mathcal T)$ 为零；下一箭头 $\sigma_*$ 的核消失，并因右接 $K_1(\mathcal K)=0$ 而满射。单位映到单位，得到所写生成元。$\square$

特别地，紧算子角中的一维投影是理想 K 群的生成元，却在较大代数中变成零：$SS^*$ 与 $1$ 由 $S$ 等价，而 $1=SS^*+P_0$。边界恰好记录了这次从理想到较大代数的丢失。

## 习题

[查看本章题解](SOLUTIONS.md#第二十七章)

<div data-mb-exercise="ch27-ex01">

**练习 27.1。** 对整数 $m,n\ge0$，取 $v=S^m(S^*)^n$。算两个缺陷投影的秩、符号和在 Toeplitz 扩张中的指标边界。

</div>

<div data-mb-exercise="ch27-ex02">

**练习 27.2。** 令 $p\in M_k(\mathbb C)$ 为秩 $r$ 的投影。对矩阵 Toeplitz 扩张，计算商酉 $z p+(1-p)$ 的边界；用 $v=p\otimes S+(1-p)\otimes1$ 直接检验。

</div>

<div data-mb-exercise="ch27-ex03">

**练习 27.3。** 若商中的投影 $p$ 有一个自伴提升 $h$，也有一个投影提升 $p_1$，直接给出连结 $\exp(2\pi i h)$ 与单位的酉路，并说明它为什么始终在 $1+M_k(J)$ 内。

</div>

<div data-mb-exercise="ch27-ex04">

**练习 27.4。** 假设扩张有保幺星同态截面 $s:Q\to D$。证明两个边界都为零，且 $K_j(D)\cong K_j(J)\oplus K_j(Q)$。用此判据否认 Toeplitz 扩张可能有这样的截面。

</div>

<div data-mb-exercise="ch27-ex05">

**练习 27.5。** 写 $P_m=S^m(S^*)^m$。分别在 $K_0(\mathcal T)$ 和 $K_0(\mathcal K)$ 中解释投影 $1-P_m$ 的类，说明两种答案为何不同。

</div>

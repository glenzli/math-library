# 第七章　删掉一行一列，为什么还能读出半圆

第二章用闭路数出了半圆分布的全部矩。这次不数高阶闭路，只问一个较粗的问题：把谱用固定宽度的核平滑，所得曲线为什么接近半圆的同样读数？关键是删掉一行一列后，被删的那些随机数仍与保留的小矩阵独立。可以先把小矩阵固定，计算那一行的平均影响，再把两个尺度接回去。

## 7.1 主子矩阵与原矩阵相差多少

考虑实对称随机矩阵 $H_n=(h_{jk})_{j,k=1}^n$，在每个 $n\ge2$ 上三角（包括对角）各元素彼此独立，均值为零。要求对 $j\ne k$
$$
\mathbb E h_{jk}^2=1/n,\qquad \mathbb E|h_{jk}|^4\le K/n^2,
\qquad
\mathbb E h_{jj}^2\le K_0/n,
\tag{7.1}
$$
$K,K_0$ 不依赖于 $n$ 或下标。不要求矩阵元素同分布，也不要求所有高阶矩存在。固定 $z=x+i\eta$、$\eta>0$，记 $R_n(z)=(zI-H_n)^{-1}$ 和 $G_n(z)=n^{-1}\operatorname{tr}R_n(z)$。这里仍用「$zI$ 减去矩阵」的符号。

**引理 7.1（Schur 补与主子矩阵读数）。** 记 $H_n^{(j)}$ 为删去第 $j$ 行和第 $j$ 列后的主子矩阵，$R_n^{(j)}=(zI-H_n^{(j)})^{-1}$，$v_j$ 为原第 $j$ 列去掉第 $j$ 项所得实向量。则
$$
(R_n)_{jj}=\bigl(z-h_{jj}-v_j^{\mathsf T}R_n^{(j)}v_j\bigr)^{-1},
\qquad
\left|n^{-1}\operatorname{tr}R_n^{(j)}-G_n\right|
\le\frac{2\pi+1}{n\eta}.
\tag{7.2}
$$
子矩阵迹仍除以 $n$，不是除以 $n-1$。

**证明。** 将坐标 $j$ 挪到第一位，对 $R_n$ 的相应列求解线性系统。若第一分量为 $a$、其余分量为 $b$，第二块方程是 $(zI-H_n^{(j)})b=v_ja$，消去 $b$ 后第一块方程成为 $(z-h_{jj}-v_j^{\mathsf T}R_n^{(j)}v_j)a=1$，给出第一式。分母的虚部至少为 $\eta$：对子矩阵的实正交特征基分解 $v_j$，二次型是非负权重乘以 $(z-\lambda)^{-1}$ 后的和，虚部非正。

再在 $H_n^{(j)}$ 的第 $j$ 个位置补一个零行和零列，使它回到 $n$ 阶。它与 $H_n$ 的差只由第 $j$ 行和第 $j$ 列组成，秩至多二（可写为两个外积之和）。补零版的归一化预解式迹为 $n^{-1}(\operatorname{tr}R_n^{(j)}+1/z)$。由命题 6.5 约束它和 $G_n$ 的差，并用 $|1/z|\le1/\eta$，即得第二式。

## 7.2 条件化以后，一个二次型可用迹替换

**引理 7.2（独立实坐标的二次型波动）。** 设 $v$ 是 $m$ 维实随机向量，坐标独立、均值为零、二阶矩为 $1/n$，且第四矩至多 $K/n^2$。对固定复对称矩阵 $B$（即 $B^{\mathsf T}=B$，不要求等于共轭转置），有
$$
\mathbb E(v^{\mathsf T}Bv)=n^{-1}\operatorname{tr}B,\qquad
\mathbb E\bigl|v^{\mathsf T}Bv-n^{-1}\operatorname{tr}B\bigr|^2
\le\frac{\max(K,2)}{n^2}\sum_{k,\ell}|B_{k\ell}|^2 .
\tag{7.3}
$$

**证明。** 由独立性与中心化，非对角项期望为零，给出第一式。把中心化后的二次型展开成
$$
\sum_k B_{kk}(v_k^2-1/n)+2\sum_{k<\ell}B_{k\ell}v_kv_\ell .
$$
不同的对角项彼此无相关；非对角部分取两个不同下标对时，至少有一个坐标只出现一次，其期望因独立与中心化为零；混合两部分也总有这样的坐标。在复平方模展开中因此只剩单项方差。各对角项的方差不超过第四矩 $K/n^2$，非对角乘积的二阶矩为 $1/n^2$。故上界是 $K n^{-2}\sum_k|B_{kk}|^2+4n^{-2}\sum_{k<\ell}|B_{k\ell}|^2$，不超过（7.3）的右端。

在引理 7.1 的情形，给定 $H_n^{(j)}$，$v_j$ 仍由独立的中心化坐标组成，并满足同样矩条件。$R_n^{(j)}$ 对称，且它的平方 Frobenius 范数不超过 $(n-1)/\eta^2$，由对子矩阵作谱分解得到。于是设 $Q_j=v_j^{\mathsf T}R_n^{(j)}v_j$、$g_j=n^{-1}\operatorname{tr}R_n^{(j)}$，有
$$
\mathbb E(Q_j\mid H_n^{(j)})=g_j,\qquad
\mathbb E|Q_j-g_j| \le \frac{\sqrt{\max(K,2)}}{\sqrt n\,\eta}.
\tag{7.4}
$$
第二式先用条件的平方模估计，再用 Cauchy–Schwarz。并没有假定不同的 $j$ 对应的二次型相互独立。

## 7.3 当误差小时，应该选二次方程的哪个根

**定理 7.3（固定虚部下的半圆变换）。** 在（7.1）的条件下，对每个固定 $z$（$\operatorname{Im}z>0$），存在只依赖于 $z,K,K_0$ 的常数 $C_z$ 使
$$
\mathbb E|G_n(z)-G_{\rm sc}(z)|\le C_z n^{-1/2},
\tag{7.5}
$$
其中 $G_{\rm sc}$ 是标准半圆分布的 Stieltjes 变换。进而对每个有界连续函数 $f$，$\int f\,d\mu_{H_n}$ 在 $L^1$ 中收敛到 $\int f\,d\mu_{\rm sc}$，特别地依概率收敛。

**证明。** $\operatorname{Im}G_n\le0$，故 $z-G_n$ 和（7.2）出现的分母的模都至少为 $\eta$。把它们的倒数作差，分母相乘的模至少为 $\eta^2$，而分子的模可由 $|h_{jj}|+|Q_j-g_j|+|g_j-G_n|$ 控制。对角平均、取期望，得到
$$
\mathbb E\left|G_n-\frac1{z-G_n}\right|
\le\frac1{\eta^2}\left(\frac{\sqrt{K_0}}{\sqrt n}
+\frac{\sqrt{\max(K,2)}}{\sqrt n\,\eta}
+\frac{2\pi+1}{n\eta}\right).
\tag{7.6}
$$
这里（7.4）控制二次型波动，引理 7.1 控制主子矩阵与原矩阵之间的差。余下的是一个近似自洽方程。

由第三章引理 3.5，$G_{\rm sc}$ 在实轴 $x>2$ 满足二次方程 $G_{\rm sc}^2-zG_{\rm sc}+1=0$。在 $\mathbb C\setminus[-2,2]$ 上，积分定义在每个紧子集上一致远离分母的零点，因而解析；用解析函数恒等定理，方程也在这里成立。$G_{\rm sc}$ 虚部为负，另一个根 $z-G_{\rm sc}$ 虚部至少为 $\eta$，所以它与 $G_n$ 之间至少隔了 $\eta$。利用二次因式分解，
$$
|G_n-G_{\rm sc}|\,|G_n-(z-G_{\rm sc})|
=|z-G_n|\left|G_n-\frac1{z-G_n}\right|.
$$
用 $|z-G_n|\le |z|+\eta^{-1}$，再代入（7.6），得到（7.5）。选根靠的是虚部所在半平面，而不是对复平方根临时规定一个实数正负号。

最后对 $f\in C_c(\mathbb R)$ 先固定 $\eta>0$。根据（6.1）并对 $x$ 积分，平滑后两份谱积分的期望绝对差由
$$
\frac1\pi\int_{\mathbb R}|f(x)|\,\mathbb E|G_n(x+i\eta)-G_{\rm sc}(x+i\eta)|\,dx
$$
控制。被积项用 $2|f(x)|/\eta$ 支配，式（7.5）及支配收敛使它趋零。再由（6.5）的统一误差将 $\eta$ 降到零，得紧支撑 $f$ 的结论。对任意有界连续 $f$，取 $0\le\chi\le1$ 紧支撑连续、且在 $[-2,2]$ 上恒为 $1$。已经知道 $\mathbb E|1-\int\chi\,d\mu_{H_n}|\to0$，所以用 $f\chi$ 的收敛加上尾部质量，得到 $f$ 的结论。

在这个证明里，$\eta$ 固定为正数；（7.5）的常数在 $\eta\downarrow0$ 时并不一致有界。矩法在本书第二章的高阶矩条件下还给出了几乎必然收敛，本章的证明没有主张同样的收敛模式，也没有给出单个特征值的位置。可以对照 [Tao 的半圆律讲义](https://terrytao.wordpress.com/2010/02/02/254a-notes-4-the-semi-circular-law/) 以及 [Benaych-Georges 与 Knowles 的讲义](https://www.unige.ch/~knowles/sc_lecture.pdf)，后者要做真正的局部估计，需更细的概率控制。

## 习题

[查看本章题解](SOLUTIONS.md#第七章)

<div data-mb-exercise="ch07-ex01">

**练习 7.1**　对 $H=\begin{pmatrix}a&b\\b&d\end{pmatrix}$，写出 $(zI-H)^{-1}$ 的第一对角元的 Schur 补表达。若 $a=d=0,b=2,z=i$，计算它并用特征值独立核对。

</div>

<div data-mb-exercise="ch07-ex02">

**练习 7.2**　设 $v$ 的三个坐标独立，各以相等概率取 $\pm n^{-1/2}$。对 $B=\begin{pmatrix}1&i&0\\i&-1&2\\0&2&3\end{pmatrix}$，计算 $\mathbb E(v^{\mathsf T}Bv)$ 和中心化后二次型的平方模期望。说明为何这里的对角项没有波动。

</div>

<div data-mb-exercise="ch07-ex03">

**练习 7.3**　令 $A_n=0$、$B_n=\theta_n e_1e_1^{\mathsf T}$，其中 $\theta_n>0$ 可趋于无穷。写出两个归一化预解式迹的差，用直接公式给一个与 $\theta_n$ 无关的界。这个界和最大特征值的变化有矛盾吗？

</div>

<div data-mb-exercise="ch07-ex04">

**练习 7.4**　取 $z=i\eta$（$\eta>0$），直接解出半圆变换的两个候选根并选择正确的一个。设 $w$ 的虚部非正、$|w|\le1/\eta$ 且 $|w-(z-w)^{-1}|\le\epsilon$，用两根相对半平面的位置给出 $|w-G_{\rm sc}(i\eta)|$ 的明确上界。

</div>

<div data-mb-exercise="ch07-ex05">

**练习 7.5**　用定理 7.3 证明，对任意固定有限开区间 $(a,b)$，落在其中的特征值的比例在 $L^1$ 中收敛到 $\mu_{\rm sc}((a,b))$。为什么这不能直接给出对随 $n$ 缩短的区间的相对误差？

</div>

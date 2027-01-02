# 第一百七十七章 锚定前向反射后向分裂的历史能量与固定正则收缩

上一章的前向后向前向算法在每步迭代中需要两次前向算子求值。本章研究前向反射后向方法，通过使用前一次前向算子取值，每次迭代仅需进行一次新的前向算子求值。由于迭代包含两个相邻位置的历史信息，引入相应能量函数，建立固定正则化强度下的线性收敛及未正则化情形的弱收敛定理。

## 177.1 反射前向后向更新

沿用第176章的假设：$H$ 为实 Hilbert 空间，$A:H\rightrightarrows H$ 极大单调，$B:H\to H$ 单调且 $L$-Lipschitz，$L>0$，$Z=\operatorname{zer}(A+B)\ne\varnothing$。第175章证明了和算子 $A+B$ 极大单调。固定锚点 $a$、正则化强度 $\varepsilon\ge0$ 与步长 $0<\tau<1/(2L)$。定义 $A_\varepsilon=A+\varepsilon(I-a)$（$\varepsilon=0$ 时即 $A$）。给定任意 $x_{-1},x_0\in H$ 后，令

$$
\boxed{x_{k+1}=
J_{\frac{\tau}{1+\tau\varepsilon}A}
\left(\frac{x_k-2\tau Bx_k+\tau Bx_{k-1}+\tau\varepsilon a}
{1+\tau\varepsilon}\right).}
$$

其图关系是

$$
\frac{x_k-x_{k+1}}{\tau}-2Bx_k+Bx_{k-1}
\in A_\varepsilon x_{k+1}.
$$

所以反射前向项等于当前值 $Bx_k$ 加上一次历史差 $Bx_k-Bx_{k-1}$；更新位置仅需调用一次预解。若保留前一次的 $B$ 值，初始化之后每步只需对 $B$ 进行一次新的求值。各新迭代点均属于 $\operatorname{dom}A$，与前章的第二次前向校正后位置可能不在定义域中不同。由于需要两个初值，算法不再是单位置映射的一步迭代。

当 $\varepsilon>0$ 时记静态零点为 $z_\varepsilon$（第173章应用于 $A+B$）；当 $\varepsilon=0$ 时取任意 $z\in Z$。以下统一记 $z$ 为相应静态解，满足 $-Bz\in A_\varepsilon z$，并引入记号

$$
e_k=x_k-z,\quad d_k=x_k-x_{k-1},\quad b_k=Bx_k-Bx_{k-1},\quad t=\tau L<1/2 .
$$

## 177.2 单调性产生的交叉项

对比 $A_\varepsilon$ 的两个图点，利用 $\varepsilon$-强单调性，得到

$$
\langle x_k-x_{k+1},e_{k+1}\rangle
\ge\tau\langle Bx_k-Bz+b_k,e_{k+1}\rangle
+\tau\varepsilon\|e_{k+1}\|^2.
$$

左端的两倍等于 $\|e_k\|^2-\|e_{k+1}\|^2-\|d_{k+1}\|^2$。在右侧，将 $Bx_k-Bz$ 写为 $Bx_{k+1}-Bz-b_{k+1}$，并以 $B$ 的单调性舍去非负的 $\langle Bx_{k+1}-Bz,e_{k+1}\rangle$，整理得

$$
\begin{aligned}
\|e_{k+1}\|^2-2\tau\langle b_{k+1},e_{k+1}\rangle
\le{}&\|e_k\|^2-2\tau\langle b_k,e_k\rangle\\
&-\|d_{k+1}\|^2-2\tau\langle b_k,d_{k+1}\rangle
-2\tau\varepsilon\|e_{k+1}\|^2.
\end{aligned}
$$

此处交叉项依赖前一迭代点的取值，符号不固定；不能直接推出平方距离每步下降。由 $\|b_k\|\le L\|d_k\|$，含历史差的交叉项上界为 $t(\|d_k\|^2+\|d_{k+1}\|^2)$。因此引入包含相邻位移平方项的历史能量。

## 177.3 正的历史能量及其严格下降

定义

$$
\mathcal H_k(z)=\|e_k\|^2-2\tau\langle b_k,e_k\rangle+\tfrac12\|d_k\|^2,
\qquad \nu=\tfrac12-t>0.
$$

由交叉项的绝对值不超过 $t(\|e_k\|^2+\|d_k\|^2)$，得双侧比较

$$
\begin{aligned}
(1-t)\|e_k\|^2+\nu\|d_k\|^2
&\le \mathcal H_k(z)\\
&\le(1+t)\|e_k\|^2+(\tfrac12+t)\|d_k\|^2.
\end{aligned}
$$

因而该能量非负，并同时控制位置误差与历史差。将上一节的交叉项估计加上 $\tfrac12\|d_{k+1}\|^2$ 后，将 $\mathcal H_k$ 的历史平方项移项，得到

$$
\boxed{\mathcal H_{k+1}(z)
\le \mathcal H_k(z)-\nu(\|d_k\|^2+\|d_{k+1}\|^2)
-2\tau\varepsilon\|e_{k+1}\|^2.}
$$

当 $\varepsilon>0$，令

$$
\gamma_\varepsilon=\min\left(
\frac{2\tau\varepsilon}{1+t},\
\frac{\nu}{\frac12+t}\right)>0,\qquad
q_\varepsilon=(1+\gamma_\varepsilon)^{-1/2}<1 .
$$

下降不等式中关于 $e_{k+1},d_{k+1}$ 的两项，利用上面的历史能量上界，两项之和至少为 $\gamma_\varepsilon\mathcal H_{k+1}(z)$。因此

$$
\boxed{\sqrt{\mathcal H_{k+1}(z_\varepsilon)}
\le q_\varepsilon\sqrt{\mathcal H_k(z_\varepsilon)}.}
$$

对固定正则化强度，归纳得 $\|x_k-z_\varepsilon\|\le (1-t)^{-1/2}q_\varepsilon^k\sqrt{\mathcal H_0(z_\varepsilon)}$，且 $\|d_k\|$ 有同阶衰减界（用 $\nu^{-1/2}$）。该结论仅为相对于静态点的历史能量收缩，不是宣称单位置距离随迭代单调。

## 177.4 未正则化算法的弱收敛

取 $\varepsilon=0$。对每个 $z\in Z$，历史能量非增且非负，故有有限极限，并且 $\sum_{k\ge0}\|d_{k+1}\|^2<\infty$，这是由下降式求和得到的。于是 $d_k\to0$、$b_k\to0$。历史能量的正下界还表明 $(x_k)$ 有界。由图关系，在 $x_{k+1}$ 处有如下和算子图元素：

$$
w_{k+1}=-\frac{d_{k+1}}{\tau}+b_{k+1}-b_k
\in (A+B)x_{k+1}.
$$

其范数至多 $(1/\tau+L)\|d_{k+1}\|+L\|d_k\|\to0$。取任意弱聚点 $u$，由于相应子列的位移趋于零，故 $x_{k+1}$ 也有同一弱极限；由和算子的极大单调性得 $u\in Z$（与全部图点比较，利用强收敛于零的图元素与有界弱收敛的位置序列传极限）。另外，因 $b_k,d_k\to0$ 且 $e_k$ 有界，对于每个 $z\in Z$，$\|x_k-z\|^2-\mathcal H_k(z)\to0$，故 $\|x_k-z\|^2$ 有极限。

若有两个不同弱聚点 $u,v\in Z$，恒等式

$$
\|x_k-u\|^2-\|x_k-v\|^2
=2\langle x_k,v-u\rangle+\|u\|^2-\|v\|^2
$$

的左边有极限。沿弱收敛于 $u$ 的子列，右边趋 $-\|u-v\|^2$；沿弱收敛于 $v$ 的子列，右边趋 $+\|u-v\|^2$，从而两点相同。Hilbert 空间有界序列弱相对序列紧，故全部 $x_k$ 弱收敛于一个零点。无正则强单调项时，上述论证一般只保证弱收敛，而非锚点最近零点的强选择。

## 177.5 历史能量为何不可省略

取二维旋转 $B=LJ$，其中 $J(x_1,x_2)=(-x_2,x_1)$ 为反对称且正交的线性映射，故 $B$ 单调（差向量与其像的内积为零），但不余强单调。取 $A=0,a=0,\varepsilon>0$，静态点为0。算法化为显式递推

$$
x_{k+1}=\frac{x_k-2\tau L J x_k+\tau L J x_{k-1}}{1+\tau\varepsilon}.
$$

取任意 $x_{-1}\ne0$ 而 $x_0=0$，则 $x_1=\tau L J x_{-1}/(1+\tau\varepsilon)\ne0$。虽然当前当前位置已经在静态点，下一步受前一个迭代位置影响而离开此点；故单点误差不可能具有每一步相对于零点的收缩不等式。但历史能量 $\mathcal H_0(0)=\frac12\|x_{-1}\|^2$ 非零，仍严格控制这次更新。若两个历史点都等于静态解，则历史能量为0且以后保持该解。这个例子也表明分析中只看当前位置不足以确定完整迭代状态。

## 习题

<div data-mb-exercise="ch177-ex01">

将锚定反射前向后向预解写成图关系，说明每步对 $B$ 的新求值次数、定义域位置及固定静态解的两个历史点条件。

</div>

<div data-mb-exercise="ch177-ex02">

从 $A_\varepsilon$ 的强单调性和 $B$ 单调性推出带 $b_k$ 交叉项的单步平方距离不等式。

</div>

<div data-mb-exercise="ch177-ex03">

建立历史能量的双侧范数比较和下降式，求固定正则化强度的收缩 $q_\varepsilon$ 及实际位置收敛率。

</div>

<div data-mb-exercise="ch177-ex04">

在 $\varepsilon=0$ 下证明相邻位置差平方可和、和算子图残差强收敛至零，并证明所有迭代点弱收敛于一个零点。

</div>

<div data-mb-exercise="ch177-ex05">

验证二维旋转例和单点距离不单调的现象。取 $L=1,\tau=1/4,\varepsilon=1$、$x_{-1}=(1,0),x_0=0$，准确计算 $x_1$、$\mathcal H_0(0),\mathcal H_1(0)$ 并验证收缩界。

</div>

[本章习题解答](SOLUTIONS.md#第一百七十七章)

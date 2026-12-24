# 第一百九十三章　矩阵符号函数与左右半平面的谱分解

对实数 $x\ne0$，符号函数把正数变为1、负数变为-1。对于具有非实特征值的一般复矩阵，可以将这一想法推广为按特征值实部的符号分类。不同于逐个元素取符号，矩阵符号函数需要作用在完整广义特征空间上，且在非正规矩阵上也有明确定义。本章建立这种谱分裂与投影的关系，并说明符号函数可以用一个依赖矩阵最小多项式的多项式准确构造。

## 193.1 广义特征空间上的定义

设 $A\in\mathbb C^{n\times n}$、$n\ge1$，所有特征值均不在虚轴上，即 $\operatorname{Re}\lambda\ne0$。根据第12章的广义特征空间分解，环境空间写为
$$
\mathbb C^n=E_+\oplus E_-,\qquad
E_+=\bigoplus_{\operatorname{Re}\lambda>0}E_\lambda,\quad
E_-=\bigoplus_{\operatorname{Re}\lambda<0}E_\lambda,
$$
其中 $E_\lambda=\ker(A-\lambda I)^n$。每个子空间均为 $A$ 不变子空间，且某一方允许是零空间。

定义矩阵符号函数 $S=\operatorname{sign}(A)$ 为在线性直和中作用如下的唯一算子：
$$
S|_{E_+}=I,\qquad S|_{E_-}=-I.
\tag{193.1}
$$
等价地，若在某组基中 $A$ 为 Jordan 块直和，符号函数在实部为正的特征值对应块上取单位矩阵、在实部为负的块上取负单位矩阵。这相当于对同一 Jordan 块全部广义特征方向取同一个符号，而不是只处理普通特征向量。其定义不依赖于所选基，因为广义特征空间本身由 $A$ 和 $\lambda$ 决定。

由 (193.1)，$S$ 满足 $S^2=I$，并与 $A$ 交换：两者都保持该直和，且 $S$ 在每个直和分量上为标量。由于 $S$ 的最小多项式整除 $(z-1)(z+1)$，其根互异，故 $S$ 可对角化。不过 $A$ 本身未必可对角化。

## 193.2 由符号构造谱投影

**命题193.1。** 定义
$$
P_+=\frac{I+S}{2},\qquad P_-=\frac{I-S}{2}.
\tag{193.2}
$$
则 $P_\pm$ 均为幂等矩阵，$P_++P_-=I$，$P_+P_-=P_-P_+=0$，并且
$$
\operatorname{im}P_+=E_+,\quad\ker P_+=E_-,\qquad
\operatorname{im}P_-=E_-,\quad\ker P_-=E_+.
$$

**证明。** 利用 $S^2=I$，计算 $P_+^2=(I+2S+S^2)/4=(I+S)/2=P_+$，另一边同理。和及相消积由代入 (193.2) 立即得到。对 $u\in E_+,v\in E_-$，有 $S(u+v)=u-v$，故 $P_+(u+v)=u$、$P_-(u+v)=v$，于是得到全部像、核关系。$\square$

所以矩阵符号函数相当于一次获得两个谱子空间的互补投影。一般两投影并不正交：它们由 $A$ 的广义特征空间直和确定，而这两个空间在原内积下不一定垂直。当 $A$ 为正规矩阵时，谱定理保证不同特征值的特征空间彼此正交，此时两个投影正交。特别对可逆 Hermitian 矩阵 $A$，有
$$
S=A(A^2)^{-1/2},
$$
因为 $A^2$ 为正定矩阵，在其共同特征基中上式的第 $i$ 个对角元为 $\lambda_i/|\lambda_i|$。这是正规实谱情形的直观公式；对一般矩阵，本章采用广义谱定义以避免对矩阵平方根分支的额外假设。

## 193.3 最小多项式构造

**定理193.2。** 记 $A$ 的最小多项式为
$$
m_A(z)=\prod_{\lambda\in\sigma(A)}(z-\lambda)^{k_\lambda}.
$$
存在多项式 $f(z)$（模 $m_A$ 唯一）满足
$$
f(z)\equiv
\begin{cases}
1\pmod{(z-\lambda)^{k_\lambda}},&\operatorname{Re}\lambda>0,\\
-1\pmod{(z-\lambda)^{k_\lambda}},&\operatorname{Re}\lambda<0,
\end{cases}
\tag{193.3}
$$
并且 $S=f(A)$。

**证明。** 不同特征值对应的多项式因子两两互素，所以多项式中国剩余定理给出唯一的模 $m_A$ 的同余类。对任何广义特征空间 $E_\lambda$，限制算子 $N=A|_{E_\lambda}-\lambda I$ 幂零，且 $N^{k_\lambda}=0$，由最小多项式在该分量上的幂零指数刻画可知。式 (193.3) 表明 $f(z)-\epsilon_\lambda$ 可被 $(z-\lambda)^{k_\lambda}$ 整除，其中 $\epsilon_\lambda$ 是1或-1。将 $A|_{E_\lambda}$ 代入该多项式等式，其乘积包含 $N^{k_\lambda}=0$，因此 $f(A)|_{E_\lambda}=\epsilon_\lambda I$。按定义 (193.1)，该多项式矩阵正是 $S$。若选择另一个同余代表，差为 $m_A$ 的倍数，代入 $A$ 后为零，所以所得矩阵不变。$\square$

特别若 $A$ 为实矩阵，则其非实特征值成共轭对出现，并且共轭特征值的最小多项式指数相同；实部符号也相同。由 (193.3)，系数共轭后的多项式 $\overline f$ 仍满足全部同余（在共轭特征值之间配对），所以 $(f+\overline f)/2$ 是一个具有实系数的代表。于是实矩阵的符号函数仍为实矩阵，即便其谱中包含非实特征值。

## 193.4 非正交谱分裂的例子

令
$$
A=\begin{pmatrix}2&1\\0&-1\end{pmatrix}.
$$
特征值为2与-1，两者不同，故最小多项式为 $(z-2)(z+1)$。由线性插值条件 $f(2)=1,f(-1)=-1$，可取 $f(z)=(2z-1)/3$。于是
$$
S=\frac{2A-I}{3}=\begin{pmatrix}1&2/3\\0&-1\end{pmatrix},\qquad
P_+=\begin{pmatrix}1&1/3\\0&0\end{pmatrix}.
$$
此处 $P_+$ 为幂等但不 Hermitian，故不是正交投影。它把向量沿 $E_-$ 投到 $E_+$，而不是沿 $E_+$ 的正交补投影。因此非正规矩阵的谱分裂通常是斜投影，不能简单用普通正交特征基计算。

## 习题

<div data-mb-exercise="ch193-ex01">

**193.1** 给 $A=\operatorname{diag}(3,-2,1+2i,-1+4i)$，求 $\operatorname{sign}(A)$ 及两个谱投影，写出它们的秩。

</div>

<div data-mb-exercise="ch193-ex02">

**193.2** 令 $A=\lambda I+N$ 为单个 Jordan 块，$\operatorname{Re}\lambda<0$。不要求 $N=0$，直接说明其矩阵符号函数为何等于 $-I$。

</div>

<div data-mb-exercise="ch193-ex03">

**193.3** 设 $A=\begin{pmatrix}1&2\\0&-1\end{pmatrix}$，求其矩阵符号函数和正谱投影，并检验投影是否正交。

</div>

<div data-mb-exercise="ch193-ex04">

**193.4** 对任意可逆 Hermitian 矩阵 $A$，证明 $A(A^2)^{-1/2}$ 为 Hermitian 酉矩阵，并说明它如何依照定义给出矩阵符号函数。

</div>

<div data-mb-exercise="ch193-ex05">

**193.5** 若最小多项式为 $(z-1)^2(z+1)$，找出一个次数小于3的多项式满足 (193.3)，并解释为何需要导数在1处也满足条件。

</div>

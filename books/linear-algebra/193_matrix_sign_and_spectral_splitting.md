# 第一百九十三章　矩阵符号函数与半平面谱分解

对实数 $x\ne0$，符号函数在正数上取1，在负数上取-1。矩阵符号函数将标量符号函数推广到复矩阵，以特征值的实部符号区分广义特征空间。它不同于逐元素符号运算，并适用于谱不交虚轴的非正规矩阵。本章建立这种谱分裂与投影的关系，并说明符号函数可由矩阵最小多项式对应的同余条件构造。

## 193.1 广义特征空间上的定义

设 $A\in\mathbb C^{n\times n}$、$n\ge1$，所有特征值均不在虚轴上，即 $\operatorname{Re}\lambda\ne0$。根据第12章的广义特征空间分解，全空间可分解为
$$
\mathbb C^n=E_+\oplus E_-,\qquad
E_+=\bigoplus_{\operatorname{Re}\lambda>0}E_\lambda,\quad
E_-=\bigoplus_{\operatorname{Re}\lambda<0}E_\lambda,
$$
其中 $E_\lambda=\ker(A-\lambda I)^n$。每个子空间均为 $A$ 不变子空间，且其中一个直和分量允许为零空间。

定义矩阵符号函数 $S=\operatorname{sign}(A)$ 为满足下列限制条件的唯一线性算子：
$$
S|_{E_+}=I,\qquad S|_{E_-}=-I.
\tag{193.1}
$$
等价地，在 $A$ 的 Jordan 标准形下，符号函数在实部为正的特征值对应块上取单位矩阵、在实部为负的块上取负单位矩阵。该定义在同一个 Jordan 块的整个广义特征空间上取相同的标量作用。其定义不依赖于所选基，因为广义特征空间本身由 $A$ 和 $\lambda$ 决定。

由 (193.1)，$S$ 满足 $S^2=I$，并与 $A$ 交换：两者都保持该直和，且 $S$ 在每个直和分量上为标量。由于 $S$ 的最小多项式整除 $(z-1)(z+1)$，其根互异，故 $S$ 可对角化。这并不要求 $A$ 可对角化。

## 193.2 互补谱投影

**命题193.1（互补谱投影）。** 定义
$$
P_+=\frac{I+S}{2},\qquad P_-=\frac{I-S}{2}.
\tag{193.2}
$$
则 $P_\pm$ 均为幂等矩阵，$P_++P_-=I$，$P_+P_-=P_-P_+=0$，并且
$$
\operatorname{im}P_+=E_+,\quad\ker P_+=E_-,\qquad
\operatorname{im}P_-=E_-,\quad\ker P_-=E_+.
$$

**证明。** 利用 $S^2=I$，计算 $P_+^2=(I+2S+S^2)/4=(I+S)/2=P_+$，另一投影同理。其和及乘积由 (193.2) 直接得到。对 $u\in E_+,v\in E_-$，有 $S(u+v)=u-v$，故 $P_+(u+v)=u$、$P_-(u+v)=v$，于是得到全部像、核关系。$\square$

所以矩阵符号函数确定两个谱子空间的互补投影。关于标准 Hermitian 内积，两个投影为正交投影当且仅当 $E_+\perp E_-$，也当且仅当 $S=S^*$：由 (193.2) 自伴性互相等价，而命题193.1给出它们的像与核。非正规矩阵的两个谱子空间一般不正交。当 $A$ 为正规矩阵时，谱定理保证不同特征值的特征空间彼此正交，此时二者均为正交投影。特别对可逆 Hermitian 矩阵 $A$，有
$$
S=A(A^2)^{-1/2},
$$
因为 $A^2$ 为正定矩阵，在其共同特征基中上式的第 $i$ 个对角元为 $\lambda_i/|\lambda_i|$。这是可逆 Hermitian 矩阵的符号函数表达式；对一般矩阵，本章采用广义特征空间定义，无须预先选定平方根。

## 193.3 最小多项式同余构造

**定理193.2（矩阵符号函数的多项式表示）。** 记 $A$ 的最小多项式为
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

**证明。** 不同特征值对应的多项式因子两两互素，所以多项式中国剩余定理给出唯一的模 $m_A$ 的同余类。对任何广义特征空间 $E_\lambda$，限制算子 $N=A|_{E_\lambda}-\lambda I$ 幂零，且 $N^{k_\lambda}=0$，这是由最小多项式在该广义特征空间上的幂零指数确定的。式 (193.3) 表明 $f(z)-\epsilon_\lambda$ 能被 $(z-\lambda)^{k_\lambda}$ 整除，其中 $\epsilon_\lambda$ 是1或-1。将 $A|_{E_\lambda}$ 代入该多项式等式，所得乘积含因子 $N^{k_\lambda}=0$，因此 $f(A)|_{E_\lambda}=\epsilon_\lambda I$。按定义 (193.1)，该多项式矩阵正是 $S$。若选取另一个同余类代表元，差为 $m_A$ 的倍数，代入 $A$ 后为零，所以所得矩阵不变。$\square$

特别地，若 $A$ 为实矩阵，则其非实特征值成共轭对出现，并且共轭特征值的最小多项式指数相同；实部符号也相同。由 (193.3)，将各系数取复共轭所得多项式 $\overline f$ 仍满足全部同余（在共轭特征值之间配对），所以 $(f+\overline f)/2$ 是一个具有实系数的代表。于是实矩阵的符号函数仍为实矩阵，即使其特征值并非全为实数。

## 193.4 斜谱投影实例

令
$$
A=\begin{pmatrix}2&1\\0&-1\end{pmatrix}.
$$
特征值为2与-1，两者不同，故最小多项式为 $(z-2)(z+1)$。由线性插值条件 $f(2)=1,f(-1)=-1$，可取 $f(z)=(2z-1)/3$。于是
$$
S=\frac{2A-I}{3}=\begin{pmatrix}1&2/3\\0&-1\end{pmatrix},\qquad
P_+=\begin{pmatrix}1&1/3\\0&0\end{pmatrix}.
$$
此处 $P_+$ 为幂等但不 Hermitian，故不是正交投影。该投影将向量沿 $E_-$ 投影至 $E_+$，而不是沿 $E_+$ 的正交补投影。因此非正规矩阵的谱分裂可能给出斜投影。但矩阵非正规并不足以断言投影必不正交；例如所有特征值均在右半平面时，$P_+=I$、$P_-=0$，无论 $A$ 是否正规。

## 习题

<div data-mb-exercise="ch193-ex01">

**193.1** 设 $A=\operatorname{diag}(3,-2,1+2i,-1+4i)$，求 $\operatorname{sign}(A)$ 及两个谱投影，并计算其秩。

</div>

<div data-mb-exercise="ch193-ex02">

**193.2** 令 $A=\lambda I+N$ 为单个 Jordan 块，$\operatorname{Re}\lambda<0$。不要求 $N=0$，证明其矩阵符号函数等于 $-I$。

</div>

<div data-mb-exercise="ch193-ex03">

**193.3** 设 $A=\begin{pmatrix}1&2\\0&-1\end{pmatrix}$，求其矩阵符号函数和正谱投影，并检验投影是否正交。

</div>

<div data-mb-exercise="ch193-ex04">

**193.4** 对任意可逆 Hermitian 矩阵 $A$，证明 $A(A^2)^{-1/2}$ 为 Hermitian 酉矩阵，并说明它如何依照定义给出矩阵符号函数。

</div>

<div data-mb-exercise="ch193-ex05">

**193.5** 若最小多项式为 $(z-1)^2(z+1)$，求一个次数小于3的多项式满足 (193.3)，并解释为何需要导数在1处也满足条件。

</div>

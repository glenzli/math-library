# 第一百五十章　切向 Dolbeault 复形与 Kohn Laplace 算子

CR 函数满足所有反全纯切向导数为零，它们是边界上一种局部复形的零次核。像内部的 Dolbeault 复形一样，可以对更高次数的切向形式定义微分和 Laplace 算子；不过边界缺少一个实切方向，所得 Laplace 算子并非通常的椭圆算子。Heisenberg 模型能让我们精确算出这一个横向方向如何经向量场括号进入算子。

## 150.1　切向反全纯微分

设 $M$ 为光滑实超曲面，$T^{0,1}M$ 是第 148 章定义的 CR 反全纯切丛，复秩为 $m$。称 $\bigwedge^q(T^{0,1}M)^*$ 的光滑截面为切向 $(0,q)$ 形式。它不是任取环境形式的系数，而是仅在 CR 反全纯方向上评价的交错多线性形式。对于这种形式 $u$，定义切向微分 $\bar\partial_b$，使用与外微分相同的交错公式：
$$
\begin{aligned}
(\bar\partial_bu)(V_0,\ldots,V_q)
 &=\sum_{j=0}^q(-1)^j V_j
       \big(u(V_0,\ldots,\widehat V_j,\ldots,V_q)\big)\\
 &\quad+\sum_{j<k}(-1)^{j+k}
       u([V_j,V_k],V_0,\ldots,\widehat V_j,\ldots,\widehat V_k,\ldots,V_q),
\end{aligned}
\tag{150.1}
$$
其中各 $V_j$ 为 $T^{0,1}M$ 的局部光滑截面。由于该分布形式可积，$[V_j,V_k]$ 仍为反全纯切场，故公式有意义。它与通常外微分相同，通过求导项与括号中的乘积项相消可验证在各 $V_j$ 上是张量性的。因为 $T^{0,1}M$ 上的括号满足 Jacobi 恒等式，(150.1) 重复两次所含二次导数的交错差为相应括号，与原括号项相消，剩余三重括号则由 Jacobi 消失，故 $\bar\partial_b^2=0$。也可局部扩张 $u$ 为复值普通形式，使用普通外微分后限制到反全纯切向量：改变扩张的差在所有这些向量上为零，而其外微分的限制也因分布闭合而为零。这从 $d^2=0$ 直接得到同样结论。

对于函数 $f$，公式变为 $(\bar\partial_b f)(V)=Vf$，其核正是 CR 函数。若环境中 $U$ 是普通 $(0,q)$ 形式，则 $U$ 作切向限制后再施 $\bar\partial_b$，与限制 $\bar\partial U$ 相同，因为普通 $dU$ 的 $\partial U$ 部分在全反全纯向量上恒为零。

## 150.2　Heisenberg 模型的微分及其伴随

在第 149 章的模型 $M=\{\operatorname{Im}w=|z|^2\}$、坐标 $(z,t)\in\mathbb C^m\times\mathbb R$，反全纯场为 $\bar L_j=\partial_{\bar z_j}-iz_j\partial_t$。限制的 $d\bar z_j$ 是这些方向的对偶框架；它们对 $\bar L_k$ 评价为 $\delta_{jk}$。因 $[\bar L_j,\bar L_k]=0$，对任意
$$
                   u=\sum_{|I|=q}u_I\,d\bar z_I
$$
有
$$
                     \bar\partial_b u=\sum_j e_j\bar L_j u,\qquad
                     e_j u=d\bar z_j\wedge u .
\tag{150.2}
$$
在这一节选择 $d\bar z_j$ 为酉框架，并以 Lebesgue 体积 $dV(z)\,dt$ 定义 $L^2$ 积分；固定常数倍的体积规范不会改变以下伴随。记 $\iota_j$ 为 $e_j$ 的点态 Hilbert 伴随，即把含第 $j$ 个槽位的反全纯形式按反对称符号收缩。于是
$$
                    \iota_j e_k+e_k\iota_j=\delta_{jk},\qquad
                   \sum_j e_j\iota_j=qI \ \text{于次数 }q.
\tag{150.3}
$$
对紧支撑光滑函数作分部积分，$\bar L_j$ 的伴随为 $-L_j$，其中 $L_j=\partial_{z_j}+i\bar z_j\partial_t$。因为两向量场的相应坐标系数对 $t$ 不变，没有散度的零阶项。这给出切向微分的形式伴随
$$
                                \bar\partial_b^*
                                      =-\sum_j\iota_j L_j .
\tag{150.4}
$$

## 150.3　Kohn Laplace 的显式公式

在紧支撑光滑切向形式上定义 Kohn Laplace 算子
$$
                          \Box_b=\bar\partial_b\bar\partial_b^*
                                               +\bar\partial_b^*\bar\partial_b.
$$
其能量二次型为 $Q_b(u)=\|\bar\partial_bu\|^2+\|\bar\partial_b^*u\|^2$，由伴随性等于 $\langle\Box_bu,u\rangle$，故非负。代入 (150.2) 和 (150.4)，使用 (150.3)：
$$
\begin{aligned}
 \Box_b
     &= -\sum_{j,k}\big(e_k\iota_j\bar L_kL_j+
                                      \iota_j e_k L_j\bar L_k\big)\\
     &= -\sum_jL_j\bar L_j+
                                  \sum_{j,k} e_k\iota_j[L_j,\bar L_k].
\end{aligned}
$$
再由 $[L_j,\bar L_k]=-2i\delta_{jk}\partial_t$，在 $(0,q)$ 形式上
$$
                         \Box_{b,q}=-\sum_{j=1}^m L_j\bar L_j
                                                      -2iq\partial_t.
\tag{150.5}
$$
在此模型中它逐系数作用，因为 Levi 配对为标准对角矩阵。对其他 CR 流形或非正交框架，可能还有连接项及非对角曲率项，不能直接使用此式。

若写 $X_j=L_j+\bar L_j,Y_j=i(L_j-\bar L_j)$，则 $L_j=(X_j-iY_j)/2,\ \bar L_j=(X_j+iY_j)/2$，且 $[X_j,Y_j]=-4\partial_t$。于是
$$
                \Box_{b,q}=-\frac14\sum_j(X_j^2+Y_j^2)
                                            +i(m-2q)\partial_t .
\tag{150.6}
$$
最高阶二次项仅包括水平实方向，因此通常不是实 $2m+1$ 维空间中的椭圆算子；横向一阶项以及这些向量场的括号却有关键作用。形式自伴随的 $i\partial_t$ 在 Fourier 变量上乘实数 $-\lambda$，故不与能量的实性矛盾。

## 150.4　Fourier 变量上的振子与次数效应

沿 $t$ 作 Fourier 变换，仍取第 149 章的规范，$\partial_t$ 变为 $i\lambda$。对每个实频率，定义在 $z$ 的无权 $L^2$ 空间中
$$
                    A_j=\partial_{\bar z_j}+\lambda z_j,\qquad
                    A_j^*=-\partial_{z_j}+\lambda\bar z_j .
$$
这是 $\bar L_j$ 与 $-L_j$ 的变换。核对
$$
                     [A_j,A_k^*]=2\lambda\delta_{jk}
$$
只需展开导数和乘法算子间的二个交换子，每个贡献 $\lambda\delta_{jk}$。式 (150.5) 化为
$$
             \widehat\Box_{b,q,\lambda}
                 =\sum_j A_j^*A_j+2\lambda q
                 =\sum_j A_jA_j^*+2|\lambda|(m-q)\quad(\lambda<0),
\tag{150.7}
$$
后一个等式由交换子给出；当 $\lambda>0$，第一式直接给下界 $2\lambda q$，当 $\lambda<0$，第二式给下界 $2|\lambda|(m-q)$。这些下界来自平方范数非负。

因而在中间次数 $0<q<m$，非零频率上总有与 $|\lambda|$ 成正比的正能量下界，而在端点 $q=0$ 或 $q=m$，一个半频轴上的下界为零，并确实有非零零能量解。例如对 $\lambda>0,q=0$，$A_jg=0$ 的解正是上一章的 Gaussian Fock 模式。对于 $\lambda<0,q=m$，取 $g=e^{\lambda|z|^2}h(\bar z)$，$h$ 反全纯，便有全部 $A_j^* g=0$；常数 $h$ 已给平方可积的非零例子。这种次数效应是下一章中间次数半阶估计及端点失败的基础。

## 习题

<div data-mb-exercise="ch150-ex01">

**练习 150.1。** 从普通外微分的限制说明 $\bar\partial_b$ 与局部扩张选择无关，并证明 $\bar\partial_b^2=0$。

</div>

<div data-mb-exercise="ch150-ex02">

**练习 150.2。** 对 $m=2$ 的模型，计算 $\bar\partial_b(u_1d\bar z_1+u_2d\bar z_2)$ 和 $\bar\partial_b^*(v\,d\bar z_1\wedge d\bar z_2)$ 的明确系数。

</div>

<div data-mb-exercise="ch150-ex03">

**练习 150.3。** 对 $m=3$，求 (150.6) 在 $q=0,1,2,3$ 四个次数的横向一阶项。

</div>

<div data-mb-exercise="ch150-ex04">

**练习 150.4。** 由一维算子 $A=\partial_{\bar z}+\lambda z$、$A^*=-\partial_z+\lambda\bar z$ 直接算 $[A,A^*]$，并证明 $\lambda<0$ 时 $A^*A$ 的能量下界至少为 $2|\lambda|$。

</div>

<div data-mb-exercise="ch150-ex05">

**练习 150.5。** 在 $m=4,q=2$ 的模型中，求 (150.7) 在正、负频率的能量下界，并比较 $q=0$ 的同类结论。

</div>

[本章习题解答](SOLUTIONS.md#第一百五十章)

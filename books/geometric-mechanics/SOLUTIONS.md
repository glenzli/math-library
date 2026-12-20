# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解。** 逐项求导，再左乘 $R^T$，得到
$$
\dot R(t)=
\begin{pmatrix}
-2\sin(2t)&-2\cos(2t)&0\\
2\cos(2t)&-2\sin(2t)&0\\
0&0&0
\end{pmatrix},
\qquad
R^T\dot R=
\begin{pmatrix}
0&-2&0\\
2&0&0\\
0&0&0
\end{pmatrix}.
$$
按定义 1.1 的叉乘记号和命题 1.2，$\omega=(0,0,2)^T$。由反向变换，
$$
b=R^Ta=(\cos(2t),-\sin(2t),1)^T,\qquad
\dot b=(-2\sin(2t),-2\cos(2t),0)^T.
$$
而 $\omega\times b=(2\sin(2t),2\cos(2t),0)^T$，所以 $\dot b=-\omega\times b$，与式 (1.1) 一致。在 $t=\pi/4$，$\dot R=\operatorname{diag}(-2,-2,0)$，有非零对角元，不是反对称矩阵。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解。** 对常值曲线 $\omega(t)=u$，式 (1.2) 化为 $u\times Iu=0$。若 $u=0$，等式成立。若 $u\ne0$，叉乘为零当且仅当 $Iu$ 是 $u$ 的标量倍数，也就是 $u$ 是 $I$ 的特征向量。因此零向量和所有非零特征向量恰好给出全部恒定解。

对 $I=\operatorname{diag}(A_1,A_2,A_3)$，若 $Iu=\lambda u$，则 $(A_j-\lambda)u_j=0$ 对每个 $j$ 成立。三个 $A_j$ 两两不等，所以非零分量至多有一个；反之，任一坐标轴上的非零向量都是特征向量。全部定点是三根坐标轴的并集，包括原点。

对 $I=\operatorname{diag}(A,A,C)$ 且 $A\ne C$，对应 $A$ 的特征空间是 $u_3=0$ 的平面，对应 $C$ 的特征空间是第三轴。任一同时具有非零横向分量和非零第三分量的向量，都不可能满足 $Iu=\lambda u$，因为这会同时要求 $\lambda=A$ 和 $\lambda=C$。所以全部定点是该平面与第三轴的并集。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解。** 命题 1.6 中 $t_0=1$，$(a,b,c)=(0,2,3)$，故 $\nu=(1-3)3/3=-2$。令 $s=t-1$，代入式 (1.3) 得
$$
\omega(t)=(2\sin(2s),\,2\cos(2s),\,3)^T.
$$
因此横向分量沿命题 1.6 所约定的负向转动，从第二轴正向出发，先转向第一轴正向。因 $r=2$ 且 $\nu=-2$，最小正周期是 $2\pi/2=\pi$。到达 $(2,0,3)^T$ 要求 $\sin(2s)=1$、$\cos(2s)=0$，即 $2s=\pi/2+2k\pi$，其中 $k\in\mathbb Z$。最小的正 $s$ 是 $\pi/4$，故所求时刻为 $1+\pi/4$。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解。** 由定义 1.3 和 $\cos^2\phi+\sin^2\phi=1$，
$$
E=\tfrac12(Ar^2+Cc^2),\qquad M^2=A^2r^2+C^2c^2.
$$
两者都不依赖于 $\phi$，因此非负的长度 $M$ 也不依赖于 $\phi$。第三分量恒为 $c$，直接求导给出
$$
(\dot\omega_1,\dot\omega_2)^T
=\dot\phi\,(-\omega_2,\omega_1)^T.
$$
命题 1.6 的证明表明，第三分量恒为 $c$ 时，式 (1.2) 的其余条件恰好是式 (1.4)，即上式中的 $\dot\phi$ 应换成 $\nu=(C-A)c/A$。因为 $(-\omega_2,\omega_1)^T$ 的长度是 $r>0$，充要条件是 $\dot\phi(t)=\nu$ 对每个 $t\in J$ 成立。

取例题 1.7 的 $A=2$、$C=3$、$r=1$、$c=2$，在 $\mathbb R$ 上取 $\phi(t)=t+t^2$。它仍给出 $E=7$ 和 $M=2\sqrt{10}$。又因 $\phi(0)=0$、$\dot\phi(0)=1$，候选曲线在 $t=0$ 的值为 $(1,0,2)^T$，导数为 $(0,1,0)^T$，二者都与例题的解相同。然而这里自由方程要求 $\dot\phi=1$ 在整个区间上成立，而 $\dot\phi=1+2t$ 只在 $t=0$ 取值 $1$，所以候选曲线不是解。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解。** 对初值 $(a,b,c)^T$，记 $r^2=a^2+b^2$。定义 1.3 给出
$$
2E_0=Ar^2+Cc^2,\qquad N=A^2r^2+C^2c^2.
$$
令 $s=Cc^2/(2E_0)$。由第一式，$s\in[0,1]$ 且 $Ar^2/(2E_0)=1-s$。第二式除以 $2E_0$，得 $q=A(1-s)+Cs$。因此存在初值的必要条件是
$$
\min(A,C)\le q\le\max(A,C).
$$
反过来，若满足这个条件，则 $s=(q-A)/(C-A)\in[0,1]$，并且所有允许的初值恰好满足
$$
a^2+b^2=\frac{2E_0(1-s)}{A},\qquad
c^2=\frac{2E_0s}{C}.
$$
两个右端均非负，总能选出这样的初值；代回能量和长度的等式即得到指定的 $E_0,N$，所以区间条件也充分。

若 $q$ 严格位于两端之间，则 $0<s<1$，从而 $r>0$ 且 $c\ne0$。初值集合是分别位于 $c$ 两个符号所对应的平面上的两个圆。由命题 1.6，每个圆都是一条完整的非恒定轨道，且两圆上的 $\nu=(C-A)c/A$ 符号相反。若 $q=A$，则 $c=0$，初值集合是平面中的一个圆，但 $\nu=0$，圆上每一点各自是一条恒定轨道。若 $q=C$，则 $r=0$，初值集合只剩第三轴上的两个点，各自也是一条恒定轨道。

</div>

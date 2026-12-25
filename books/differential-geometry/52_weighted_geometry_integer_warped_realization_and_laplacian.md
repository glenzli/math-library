# 第五十二章　有限有效维究竟多出来什么：把光滑权重理解为一个收缩或膨胀的纤维

第四十八至五十一章多次出现加权 Ricci 张量中的 $\nabla f$ 平方项，以及有效维数 $N$ 大于真实底维数 $n$ 的现象。若 $N-n$ 恰为正整数，就能用一个具体的高维度量解释这些公式：在底流形每一点加上同一个纤维，但让纤维的尺度随底点变化。这个构造同时说明加权曲率下界为何不等价于整个高维流形的 Ricci 下界。

## 52.1 选择恰当的纤维尺度

令 $(M^n,g)$ 为 Riemann 流形，$f$ 光滑，$(K^k,h)$ 为闭 Riemann 流形，$k\ge1$ 为整数。设

$$
 N=n+k,\qquad a=e^{-f/k}>0,\qquad
 \bar M=M\times K,\qquad \bar g=g+a^2h.
$$

$g,h$ 及 $a$ 均按投影拉回到乘积。称来自 $M$ 的向量为水平，来自 $K$ 的向量为垂直。纤维在底点 $x$ 上的体积恰是 $a(x)^k\operatorname{vol}_hK=e^{-f(x)}\operatorname{vol}_hK$，所以对任意非负或可积底函数 $u$，

$$
 \int_{\bar M}(u\circ\pi)\,d\operatorname{vol}_{\bar g}
 =\operatorname{vol}_hK\int_M u e^{-f}\,d\operatorname{vol}_g .
 \tag{52.1}
$$

因此自然的底测度正是加权测度 $d\mu=e^{-f}d\operatorname{vol}_g$，而带权因子来自每个纤维的整体体积，而不是额外选择的积分规则。

## 52.2 平方项从哪里来

取从底提升的场 $X,Y$ 及从纤维提升的场 $U,V$。两种提升互相交换；利用 Koszul 公式可逐项得到

$$
 \bar\nabla_XY=\nabla_XY,\qquad
 \bar\nabla_XU=\bar\nabla_UX=X(\log a)U,\qquad
 \bar\nabla_UV=\nabla^h_UV-\bar g(U,V)\nabla\log a .
 \tag{52.2}
$$

例如 $2\bar g(\bar\nabla_XU,V)=X(a^2h(U,V))$，而 $2\bar g(\bar\nabla_UV,X)=-X(a^2h(U,V))$，分别给出第二、三式的尺度项。其余分量按照相应底或纤维的 Koszul 公式还原。这样无需假定底维数为一。

约定曲率 $R(A,B)C=\nabla_A\nabla_BC-\nabla_B\nabla_AC-\nabla_{[A,B]}C$，与本书之前章节一致。若 $X,Y$ 为底正交单位向量，$E_i=a^{-1}\tilde E_i$ 为 $\bar g$-标准纤维向量（$\tilde E_i$ 是 $h$-标准），由 (52.2) 得三种截面曲率

$$
 \begin{aligned}
 \bar K(X,Y)&=K_g(X,Y),\\
 \bar K(X,E_i)&=-\frac{\nabla^2a(X,X)}a,\\
 \bar K(E_i,E_j)&=\frac{K_h(\tilde E_i,\tilde E_j)-|\nabla a|^2}{a^2}.
 \end{aligned}
 \tag{52.3}
$$

具体地，对固定提升 $X,U$，水平部分的 $\bar R(U,X)X$ 实际为零，垂直部分是 $-(\nabla^2a(X,X)/a)U$，因为沿 $X$ 的两次纤维缩放产生 $X(X\log a)+(X\log a)^2-(\nabla_XX)\log a$。纯垂直曲率的新增项则来自 (52.2) 的水平分量再对纤维求导：它在正交平面上贡献 $-|\nabla\log a|^2$，而纤维自身的曲率因长度放大成为 $K_h/a^2$。

沿水平单位向量缩并，得到

$$
 \bar{\operatorname{Ric}}(X,X)=\operatorname{Ric}_g(X,X)
                 -k\frac{\nabla^2a(X,X)}a .
$$

由于 $a=e^{-f/k}$，

$$
 \frac{\nabla^2 a}a=-\frac1k\nabla^2f+\frac1{k^2}df\otimes df ,
$$

所以恰有

$$
 \boxed{\bar{\operatorname{Ric}}|_{TM\times TM}=
        \operatorname{Ric}_g+\nabla^2f-\frac{df\otimes df}k
        =\operatorname{Ric}_f^N.}
 \tag{52.4}
$$

这是纯几何意义上有限有效维修正项的来源。对非整数 $N-n$，前几章的代数定义与比较定理仍可成立，但这里的整数维纤维构造不能照搬。

## 52.3 垂直曲率是另一个条件

进一步用 (52.3) 缩并，并极化二次型。垂直单位向量 $E=a^{-1}\tilde E$ 满足

$$
 \bar{\operatorname{Ric}}(E,E)
 =a^{-2}\operatorname{Ric}_h(\tilde E,\tilde E)
   -\frac{\Delta a}a-(k-1)\frac{|\nabla a|^2}{a^2}.
 \tag{52.5}
$$

其中第一项无须假定纤维常曲率。交叉分量 $\bar{\operatorname{Ric}}(X,E)=0$：由 (52.2) 有 $\bar R(X,Y)U=0$（缩放一形式 $d\log a$ 闭）及 $\bar R(U,V)X=0$（$X(\log a)$ 沿纤维不变，纤维提升的联络无挠）。再用曲率张量的对称性，水平迹与垂直迹均为零。

把最后两项写成 $f$ 的函数，

$$
 -\frac{\Delta a}a-(k-1)\frac{|\nabla a|^2}{a^2}
      =\frac{\Delta f-|\nabla f|^2}k
      =\frac{L_fu}k\bigg|_{u=f},
 \tag{52.6}
$$

这里 $L_f=\Delta-\langle\nabla f,\nabla\cdot\rangle$，采用与第四十八章相同的符号。因此即使 (52.4) 满足正 Ricci 下界，(52.5) 仍可能不满足同样下界。最简单的反例是 $f$ 常数，底上 Ricci 正而纤维是平坦环面，垂直 Ricci 仍为零。

总标量曲率由水平迹与垂直迹相加，得

$$
 \bar R=R_g+2\Delta f-(1+1/k)|\nabla f|^2+a^{-2}R_h .
 \tag{52.7}
$$

特别地，$R_g+\Delta f-|\nabla f|^2/k$ 是水平 Ricci 迹，并非总标量曲率；二者在厚度变化的纤维上不能混用。

## 52.4 加权 Laplace 与底 Hessian 的恢复

若 $u$ 是底函数，也把它视作高维函数。其 $\bar g$-梯度就是底梯度，Hessian 的水平块为底 Hessian，交叉块为零，垂直块由 (52.2) 得

$$
 \bar\nabla^2u(E_i,E_j)=\delta_{ij}\langle\nabla u,\nabla\log a\rangle
 =-\frac{\delta_{ij}}k\langle\nabla u,\nabla f\rangle .
$$

因此高维 Hessian 的迹和平方范数分别为

$$
 \begin{aligned}
 \bar\Delta u&=\Delta u-\langle\nabla f,\nabla u\rangle=L_fu,\\
 |\bar\nabla^2u|^2&=|\nabla^2u|^2+\frac{\langle\nabla f,\nabla u\rangle^2}k.
 \end{aligned}
 \tag{52.8}
$$

高维 Bochner 公式限制于底函数时，结合 (52.4)、(52.8)，右侧的 $df$ 平方正好抵消，恢复第四十八章

$$
 \tfrac12 L_f|\nabla u|^2
 =|\nabla^2u|^2+\operatorname{Ric}_f^\infty(\nabla u,\nabla u)
                  +\langle\nabla u,\nabla L_fu\rangle .
$$

而对高维 Hessian 使用迹不等式 $|\bar\nabla^2u|^2\ge(\bar\Delta u)^2/N$，恰好给出加权 Hessian 的有限维配方。它取等当且仅当高维 Hessian 是相同的纯迹型，即

$$
 \nabla^2u=\frac{L_fu}N g,\qquad
 -\frac{\langle\nabla f,\nabla u\rangle}k=\frac{L_fu}N .
 \tag{52.9}
$$

这组等号条件会在下一章的边界谱估计中决定能否达到虚拟维的尖锐模型值。

## 习题

<div data-mb-exercise="ch52-ex01">

**练习 52.1。** 令底维 $n=2,k=1$，底为平直平面且 $f(x,y)=-x$，纤维为单位圆。求水平两个主 Ricci 值、垂直 Ricci 及总标量曲率。

</div>

<div data-mb-exercise="ch52-ex02">

**练习 52.2。** 设底 $S^n$ 为单位圆球，$f=c$ 为常数，纤维为平坦 $k$ 维环面。验证水平有限维 Ricci 正、垂直 Ricci 零，并写出高维体积与底加权体积之比。

</div>

<div data-mb-exercise="ch52-ex03">

**练习 52.3。** 对底函数 $u$，利用 (52.2) 从 Hessian 定义直接推导 (52.8) 中垂直项及 Laplace 公式。

</div>

<div data-mb-exercise="ch52-ex04">

**练习 52.4。** 若 $n=2,k=3$，在一点 $\Delta u=4$ 且 $\langle\nabla f,\nabla u\rangle=-6$，求高维 Laplace、垂直 Hessian 的各特征值。若底 Hessian 恰为 $2g$，验证高维迹不等式的等号。

</div>

<div data-mb-exercise="ch52-ex05">

**练习 52.5。** 令底为 Euclidean 空间、$f(x)=-kbx_1$，纤维平坦，$b>0$。求水平径向和其余方向的 Ricci、垂直 Ricci，并核对 (52.7) 的标量迹。

</div>

[查看本章题解](SOLUTIONS.md#第五十二章)

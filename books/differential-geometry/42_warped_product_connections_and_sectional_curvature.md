# 第四十二章　把一族等距切片按不同尺度连接起来，径向和切向曲率为何读出不同的导数

本章研究底空间为区间的翘曲积。度量以正的翘曲函数确定各切片的整体尺度；通过 Koszul 公式推导其 Levi-Civita 联络及完整曲率张量，得到径向截面和切片截面曲率公式，再分析测地线方程、守恒量与径向 Jacobi 场。

## 42.1 一维底的翘曲积

设 $I\subset\mathbb R$ 是开区间，$(N^m,h)$ 是黎曼流形，$m\ge1$，$f:I\to(0,\infty)$ 为光滑函数。在 $M=I\times N$ 上定义

$$
 g=dr^2+f(r)^2h.
 \tag{42.1}
$$

称之为一维底的翘曲积（warped product）。记 $T=\partial_r$，而 $X,Y,Z$ 为 $N$ 上向量场自然提升到积流形、不依赖 $r$ 的切片方向场。于是 $[T,X]=0,\ g(T,T)=1,\ g(T,X)=0,\ g(X,Y)=f^2h(X,Y)$。在每一点，若 $E_i$ 为 $h$ 标准正交基，则 $T,f^{-1}E_i$ 为 $g$ 标准正交基。

**定理 42.1（联络公式）。** 对 (42.1) 的 Levi–Civita 联络，

$$
 \begin{aligned}
 \nabla_T T&=0,\qquad \nabla_T X=\nabla_XT=(f'/f)X,\\
 \nabla_XY&=\nabla^h_XY-ff'h(X,Y)T .
 \end{aligned}
 \tag{42.2}
$$

**证明。** 用 Koszul 公式

$$
 \begin{aligned}
 2g(\nabla_A B,C)={}&A\,g(B,C)+B\,g(C,A)-C\,g(A,B)\\
 &-g(A,[B,C])+g(B,[C,A])+g(C,[A,B]).
 \end{aligned}
$$

代入 $A=B=T$，无论 $C=T$ 还是切片方向，右侧均为零，故得第一式。令 $A=T,B=X,C=Y$，仅 $Tg(X,Y)=2ff'h(X,Y)$ 非零；$C=T$ 时为零，故 $\nabla_T X=(f'/f)X$。由无挠性及 $[T,X]=0$ 得 $\nabla_XT=\nabla_TX$。最后令 $A=X,B=Y,C=T$，得径向分量 $-ff'h(X,Y)$；若 $C=Z$ 为切片方向，则各项等于 $f^2$ 倍 $h$ 的 Koszul 公式（由于切片向量场对 $f$ 的导数为零），故切片分量为 $\nabla^h_XY$。证毕。

在固定切片 $r=r_0$ 上诱导度量为 $f(r_0)^2h$。若法向取 $T$，以第二基本形式 $\mathrm{II}(X,Y)=g(\nabla_XY,T)$ 的约定，它等于 $-(f'/f)g(X,Y)$。因此每个切片都是全脐超曲面，主曲率在此约定下均为 $-f'/f$。

## 42.2 曲率算子的完全分解

采用第八章的曲率约定

$$
 R(A,B)C=\nabla_A\nabla_B C-\nabla_B\nabla_A C-\nabla_{[A,B]}C
$$

以及 $K(A,B)=g(R(A,B)B,A)/(|A|^2|B|^2-g(A,B)^2)$。

**定理 42.2（径向与切片曲率公式）。** 对上述独立于 $r$ 的切片方向场，

$$
 \begin{aligned}
 R(T,X)T&=\frac{f''}{f}X,\\
 R(T,X)Y&=-ff''h(X,Y)T,\\
 R(X,Y)T&=0,\\
 R(X,Y)Z&=R^h(X,Y)Z-(f')^2\big(h(Y,Z)X-h(X,Z)Y\big).
 \end{aligned}
 \tag{42.3}
$$

因此对非零切片方向 $X$，以及切片中线性独立 $X,Y$，

$$
 \boxed{K_g(T,X)=-\frac{f''}f,\qquad
 K_g(X,Y)=\frac{K_h(X,Y)-(f')^2}{f^2}.}
 \tag{42.4}
$$

**证明。** 先算第一式，令 $a=f'/f$，由 (42.2) 有 $\nabla_T(aX)=(a'+a^2)X$，而 $\nabla_X\nabla_TT=0$，故 $R(T,X)T=(f''/f)X$。第二式中，

$$
 \begin{aligned}
 \nabla_T\nabla_XY&=a\nabla_X^hY-(ff')'h(X,Y)T,\\
 \nabla_X\nabla_TY&=a\nabla_X^hY-aff'h(X,Y)T.
 \end{aligned}
$$

相减给 $-ff''h(X,Y)T$。第三式由 $\nabla_XT=aX$、$X(a)=Y(a)=0$ 和无挠性立即得到。第四式若只看切片分量，$\nabla_X\nabla_YZ$ 的切片项是
$\nabla^h_X\nabla^h_Y Z-(f')^2h(Y,Z)X$，相减再去掉括号项给所述切片公式。其径向分量为零，因为曲率的度量反对称性给 $g(R(X,Y)Z,T)=-g(Z,R(X,Y)T)=0$。于是 (42.3) 全部成立。

第一类截面，由 $R(T,X)X=-ff''h(X,X)T$，分母为 $f^2h(X,X)$，得 $-f''/f$。第二类截面分子等于 $f^2(K_h-(f')^2)$ 乘以 $h(X,X)h(Y,Y)-h(X,Y)^2$，分母为同一因子乘 $f^4$，得第二式。证毕。

若切片的所有截面曲率相同，记为 $k$，且在某个 $r$ 处满足 $-f''/f=(k-(f')^2)/f^2=C$，则 $g$ 在该切片各点的全部二维截面曲率均为 $C$。事实上，(42.3) 与常曲率张量 $R(A,B)C'=C(g(B,C')A-g(A,C')B)$ 逐项一致，由三线性即覆盖所有输入。此处的结论依赖完整曲率张量公式，而不是仅根据两类特殊平面曲率相等推出。

## 42.3 三个常曲率模型与一个非恒定模型

取 $N=S^m$，$h$ 为单位球面的标准常曲率 $1$ 度量；当 $m\ge2$，(42.4) 的两类曲率均有意义。

- $f(r)=r$，$I=(0,\infty)$：两类曲率为零。这就是 Euclidean 空间去除原点后的极坐标模型。
- $f(r)=\sin r$，$I=(0,\pi)$：两类均为 $1$。球面中从南北两极去掉极点得到此模型。
- $f(r)=\sinh r$，$I=(0,\infty)$：两类均为 $-1$。

以上结论由 $f''$ 及恒等式 $1-\cos^2r=\sin^2r,\ 1-\cosh^2r=-\sinh^2r$ 直接得到。这里仅讨论开区间上的度量；若要在尺度函数的零点处补入球极，还须验证极坐标度量的光滑延拓，不能假定任意零点均可补为光滑流形上的点。

另一方面，取 $f(r)=e^r$ 且令 $N$ 为单位球面，则 $K_g(T,X)=-1$，而切片截面曲率为 $e^{-2r}-1$，并非常数。因此径向截面曲率恒为同一负数，并不蕴含环境具有常负截面曲率。

## 42.4 径向测地线、切片速度和 Jacobi 场

沿曲线 $\gamma(s)=(r(s),y(s))$，把 (42.2) 代入 $\nabla_{\dot\gamma}\dot\gamma=0$，得到

$$
 r''=ff'|\dot y|_h^2,\qquad
 \nabla^h_{\dot y}\dot y+2\frac{f'}f\,r'\dot y=0.
 \tag{42.5}
$$

**命题 42.3（角向动量和径向有效方程）。** 沿任意参数化测地线，$f(r)^2\dot y$ 关于 $h$ 的沿路协变导数为零。因此 $\ell=f(r)^2|\dot y|_h$ 为常数。对于单位速测地线，

$$
 (r')^2+\frac{\ell^2}{f(r)^2}=1.
 \tag{42.6}
$$

**证明。** (42.5) 的第二式乘 $f^2$ 后由乘积法则成为 $\nabla^h_s(f^2\dot y)=0$。其 $h$ 范数常值，得 $\ell$。单位速条件 $g(\dot\gamma,\dot\gamma)=(r')^2+f^2|\dot y|_h^2=1$ 代入 $\ell$ 即得。证毕。

当 $\ell=0$ 时，$y$ 恒定且 $r'=\pm1$，故为径向单位速测地线。沿该线，在切片中固定向量 $X$，则 $f^{-1}X$ 为平行向量场：由 (42.2) 得 $\nabla_T(f^{-1}X)=0$。改变径向线的固定切片点，构造测地线变分，其变分场为 $J=X=f(f^{-1}X)$，满足 Jacobi 方程

$$
 \nabla_T^2J+R(J,T)T=0,
$$

第二协变导数为 $(f''/f)J$，而由 (42.3) 曲率项为 $-(f''/f)J$，两者相消。由此可将尺度函数解释为该径向测地线族的横向 Jacobi 长度倍率。

## 习题

<div data-mb-exercise="ch42-ex01">

**练习 42.1。** 令 $f(r)=a>0$ 为常数，求 (42.2) 联络及径向、切片的截面曲率。解释它与普通黎曼直积是否一致。

</div>

<div data-mb-exercise="ch42-ex02">

**练习 42.2。** 取 $N$ 为平直环面，$f(r)=e^r$。证明翘曲积在所有截面上都具有曲率 $-1$。

</div>

<div data-mb-exercise="ch42-ex03">

**练习 42.3。** 取 $N=S^m$ 为单位球，$f(r)=2\sin(r/2)$，$0<r<2\pi$。计算两类截面曲率并给出全部截面曲率。

</div>

<div data-mb-exercise="ch42-ex04">

**练习 42.4。** 令 $\gamma$ 为单位速测地线、$f(r)=r$ 且 $\ell>0$。用 (42.6) 证明沿该曲线 $r\ge\ell$；再用 (42.5) 说明若在 $r=\ell$ 达到径向最低点，该点的二阶径向导数为正。

</div>

<div data-mb-exercise="ch42-ex05">

**练习 42.5。** 在间隔内取两条径向单位速测地线，其间变分场为 $J=X$。求 $\frac d{dr}|J|_g$ 与 $\frac{d^2}{dr^2}|J|_g$，说明如何由非零变分场范数读出径向截面曲率。

</div>

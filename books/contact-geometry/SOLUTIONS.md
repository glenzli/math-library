# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解答。** $F$ 的前两个坐标就是参数，所以 $dF$ 处处有秩 $2$。拉回公式对这里的 $C^2$ 映射仍适用，给出
$$
F^*\alpha=du-y\,dx=(u_x-y)\,dx+u_y\,dy.
$$
在一点，图的切平面与 $\ker\alpha$ 相等，当且仅当这个拉回在该点取零值。这里用到了两个平面都是二维的。因此所求条件是 $u_x=y$ 且 $u_y=0$。

若两个等式在非空开子集上恒成立，分别对第一个式子求 $y$ 偏导、对第二个式子求 $x$ 偏导，得到 $\partial_y(u_x)=1$ 和 $\partial_x(u_y)=0$。这与 $C^2$ 函数的混合偏导相等矛盾。

对 $u(x,y)=xy$，有 $u_x=y$、$u_y=x$，所以相切恰好发生在 $D$ 内满足 $x=0$ 的参数点。空间中的相切点就是这些参数点对应的 $(0,y,0)$。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解答。** 由命题 1.10，$z'=yx'=2t^2$，故
$$
\Gamma(t)=\left(t^2,t,\frac23t^3\right).
$$
它的速度是 $(2t,1,2t^2)$，在 $t=0$ 处为 $(0,1,0)$，所以提升在那里仍然正则。事实上它处处正则。

投影到 $(x,z)$ 平面得到 $(t^2,\frac23t^3)$。任何包含 $0$ 的开区间都同时含有某对 $t$ 与 $-t$，其中 $t>0$。这两个参数给出相同的 $x=t^2$，但给出不同的高度 $\frac23t^3$ 和 $-\frac23t^3$。因此这样的整段投影不能写成单值的高度图。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解答。** 在每条边上用命题 1.10 的方程 $z'=yx'$ 积分，并把上一条边的终点高度作为下一条边的初值。第一条边上 $y=0$，高度不变；第二条边上 $x=a$，高度也不变。第三条边上 $y=b$，$x$ 从 $a$ 减到 $0$，高度增量为 $b(0-a)=-ab$。第四条边上 $x=0$，高度保持在第三条边的终点值。因而五个依次经过的顶点高度为
$$
z_0,\quad z_0,\quad z_0,\quad z_0-ab,\quad z_0-ab.
$$
首尾高度差是 $-ab\ne0$，与 $z_0$ 无关，所以不能通过改变初始高度使提升闭合。反向行走时，只有 $y=b$ 的那条边仍有非零贡献，这时 $x$ 从 $0$ 增加到 $a$，故总高度增量为 $ab$。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解答。** 由乘积法则，$d\beta=df\wedge\alpha+f\,d\alpha$。含有两次 $\alpha$ 的楔积项为零，故由命题 1.2，
$$
\beta\wedge d\beta=f^2\alpha\wedge d\alpha
=f^2\,dx\wedge dy\wedge dz.
$$
由定义 1.1，$\beta$ 在整个 $\mathbb R^3$ 上是接触形式，当且仅当 $f$ 处处非零。这时乘以 $f(p)$ 不改变 $\alpha_p$ 的核。若 $f(p)=0$，则 $\beta_p$ 是零一形式，其核是整个 $T_p\mathbb R^3$，不再等于 $\ker\alpha_p$。

取 $f=e^x$，有
$$
d\beta=e^x dx\wedge(dy+dz).
$$
设 $R=a\partial_x+b\partial_y+c\partial_z$。将 $\partial_y$ 和 $\partial_x$ 分别代入定义 1.7 的第二个条件，得到 $a=0$、$b+c=0$。反过来，这两个等式使 $dx(R)=0$ 且 $(dy+dz)(R)=0$，因而第二个条件对所有向量成立。第一个条件给出 $e^x(c-ya)=1$，即 $c=e^{-x}$。所以唯一的解是
$$
R_\beta=e^{-x}(\partial_z-\partial_y).
$$
它的 $y$ 分量处处非零，而命题 1.8 中的 $R_\alpha=\partial_z$ 没有 $y$ 分量。两个场在任何一点都不共线。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解答。** 和命题 1.2 中的计算一样，
$$
d\alpha_g=g'(y)\,dx\wedge dy,\qquad
\alpha_g\wedge d\alpha_g=g'(y)\,dx\wedge dy\wedge dz.
$$
因此在点 $(x,y,z)$ 满足接触条件，当且仅当 $g'(y)\ne0$。

先证必要性。设 $F=(X,Y,Z):W\to\mathbb R^3$ 是所求浸入，且 $F(q_0)=p$。由相切条件，$F^*\alpha_g=0$，再由引理 1.4，
$$
0=F^*(d\alpha_g)=g'(Y)\,dX\wedge dY.
$$
在任一点 $(x,y,z)$，$\ker\alpha_g$ 由向量 $(a,b,g(y)a)$ 组成，投影到前两个分量给出到 $\mathbb R^2$ 的线性同构。由定义 1.3，$dF_q$ 把参数域的切空间同构地映到这个核，因此 $(dX_q,dY_q)$ 也是同构，$(dX\wedge dY)_q\ne0$。上式便给出 $g'(Y(q))=0$，对所有 $q\in W$ 成立。

还需说明 $Y$ 的取值不只包含 $y_0$。因为 $dY_{q_0}\ne0$，可选参数域的向量 $v$，使 $dY_{q_0}(v)>0$。$W$ 是开集，所以 $q_0+sv$ 在 $s$ 充分小时仍属于 $W$。函数 $s\mapsto Y(q_0+sv)$ 在 $0$ 处导数为正，故在充分小的一正一负两个 $s$ 处分别取到大于和小于 $y_0$ 的值。由介值定理，$Y(W)$ 包含 $y_0$ 的一个开邻域。$g'$ 在这个邻域内恒为零，由中值定理，$g$ 在那里为常数。

再证充分性。若 $g$ 在包含 $y_0$ 的开区间 $J$ 上恒为 $k$，取
$$
F(s,t)=(s,t,z_0+k(s-x_0)),\qquad (s,t)\in\mathbb R\times J.
$$
它在 $(x_0,y_0)$ 处取值为 $p$，前两个分量保证它是浸入，而且 $F^*\alpha_g=(k-g(t))\,ds=0$。于是这张曲面处处相切。

最后，$g(y)=y^2$ 时，接触条件在 $y=0$ 处失效，但 $g$ 在 $0$ 的任何开邻域上都不是常数。由必要性，仍没有处处相切的局部浸入曲面经过这些点。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 题解。** 由 $x'=-e^{-t}$ 和 $z'=(1-t)e^{-t}$，得到 $y=z'/x'=t-1$。因为 $x'$ 处处非零，命题 2.2 给出唯一的接触提升
$$
\gamma(t)=(e^{-t},t-1,te^{-t}).
$$
另一方面，$x=e^{-t}$ 的取值范围是 $x>0$，且 $t=-\ln x$，所以 $f(x)=-x\ln x$。求导得 $f'(x)=-\ln x-1$，代入 $x=e^{-t}$ 得 $f'(e^{-t})=t-1$，与参数计算一致。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 题解。** 原曲线有 $F'(0)=0$、$F''(0)=(0,4)$ 和 $F'''(0)=(18,0)$。行列式为 $-72$，故 $0$ 是普通尖点。因为 $x''(0)=0$，命题 2.7 说明它没有穿过 $0$ 的接触提升。也可直接看出障碍：对 $0<|t|<1/2$，其斜率为 $4/[t(9+4t)]$，不可能延拓为有限的 $y(0)$。

交换后，$x(t)=2t^2$，$z(t)=3t^3+t^4$。对 $t\ne0$，
$$
\frac{z'}{x'}=\frac{9t^2+4t^3}{4t}=\frac94t+t^2.
$$
这个多项式是斜率的唯一连续延拓，在 $0$ 处的导数是 $9/4$。由于 $x'$ 仅在 $0$ 为零，命题 2.4 给出唯一的接触提升 $(2t^2,\frac94t+t^2,3t^3+t^4)$。交换后的尖点在原点，$x''(0)=4$、$z''(0)=0$，故由命题 2.7，切线是 $z=0$。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 题解。** 对 $t\ne0$，有
$$
\frac{z'}{x'}=\frac{5t^4-3t^2}{2t}=\frac{5t^3-3t}{2}.
$$
右端光滑延拓到整个区间，且在 $0$ 处的导数是 $-3/2$。由命题 2.4，唯一的接触提升为
$$
\gamma(t)=\left(t^2,\frac{5t^3-3t}{2},t^3(t^2-1)\right).
$$
若 $s<t$ 且 $F(s)=F(t)$，由 $s^2=t^2$ 得 $s=-t$，且 $t>0$。因为 $z(t)=t^3(t^2-1)$ 是奇函数，$z(-t)=z(t)$ 要求 $z(t)=0$，因此 $t=1$。唯一一对是 $(-1,1)$，对应平面点 $(1,0)$。两个参数的斜率分别是 $-1$ 和 $1$，所以提升取到的是不同的点 $(1,-1,0)$ 和 $(1,1,0)$。其余不同参数的前投影本就不同，提升也不可能重合。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 题解。** 对 $t\ne0$，$x'=4t^3$，故
$$
\frac{z'}{x'}=a+\frac54bt+\frac32t^2.
$$
两侧极限都是 $a$，唯一光滑延拓就是这个多项式。它在 $0$ 处的导数为 $5b/4$。因为 $x'$ 仅在 $0$ 为零，命题 2.4 说明，恰在 $b\ne0$ 时有接触提升，$a$ 可以任取；提升为 $(t^4,a+\frac54bt+\frac32t^2,at^4+bt^5+t^6)$。无论 $a,b$ 如何取，$F''(0)=(0,0)$，所以按定义 2.6，$0$ 都不是普通尖点。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 题解。** 先核对光滑性。令 $u=1/t^2$。给定非负整数 $N$，取整数 $k>N/2$，由 $e^u\ge u^k/k!$ 得 $u^{N/2}e^{-u}\le k!u^{N/2-k}\to0$。这就给出了提示中的极限。

在 $t\ne0$ 的两侧，$p(t)$ 和 $|t|p(t)$ 分别写成 $e^{-1/t^2}$ 和 $\pm t e^{-1/t^2}$。逐次求导，每阶导数都是 $e^{-1/t^2}$ 乘以有限个整数次幂 $t^j$ 的线性组合：对幂求导仍是幂，对指数因子求导则多出因子 $2t^{-3}$。由上面的极限，这些导数都趋于零，即使再除以 $t$ 也仍趋于零。因此可用差商逐阶证明它们在 $0$ 处的导数存在且都等于零：若第 $j$ 阶导数在 $0$ 处为零，则它在 $0$ 处的差商就是该阶导数除以 $t$，极限为零。每一阶导数也因左右极限为零而连续。故 $p$ 和 $|t|p(t)$ 都光滑，微积分基本定理随即给出 $F$ 的光滑性。

现在 $x'=p$，$z'=|t|p(t)$，所以在 $t\ne0$ 时，$z'/x'=|t|$，极限为零。唯一连续延拓是 $|t|$ 本身，它在 $0$ 处左右导数不同，因而没有光滑延拓。由命题 2.4，不存在穿过 $0$ 的接触提升。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解。** 有
$$
d\beta=2x\,dx\wedge dz+dx\wedge dy,\qquad
\beta\wedge d\beta=(1+x^2)\,dx\wedge dy\wedge dz ,
$$
所以接触条件处处成立。写 $R=a\,\partial_x+b\,\partial_y+c\,\partial_z$，收缩给 $a\,dy+2xa\,dz-(b+2xc)\,dx$，故需有 $a=0$、$b=-2xc$。又 $\beta(R)=(1+x^2)c=1$，得到
$$
R_\beta=\frac{\partial_z-2x\,\partial_y}{1+x^2}.
$$
从 $(x_0,y_0,z_0)$ 出发时 $x$ 保持 $x_0$；另外两个速度均是常数，所以时间 $t$ 后到达
$$
\left(x_0,\ y_0-\frac{2x_0 t}{1+x_0^2},\ z_0+\frac{t}{1+x_0^2}\right).
$$
公式实际上对全部实时间都有定义。$R_\beta$ 与 $\partial_z$ 平行恰在 $x=0$ 时成立。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解。** $f=e^x$，所以 $f^{-2}df=e^{-x}dx$。在 $\xi$ 的基 $A=\partial_x+y\partial_z,\ B=\partial_y$ 中，若 $Z=aA+bB$，则 $\iota_Zd\alpha=a\,dy-b\,dx$。分别在 $A,B$ 上求值与右端比较，得 $a=0,\ b=-e^{-x}$，因此
$$
R_{e^x\alpha}=e^{-x}(\partial_z-\partial_y).
$$
从 $(x_0,y_0,z_0)$ 出发的轨道是 $(x_0,y_0-e^{-x_0}t,z_0+e^{-x_0}t)$。原来的 Reeb 轨道在给定 $x_0$ 后还保持 $y$ 不变；现在线的方向有非零 $y$ 分量，且保持的是 $y+z$。任何重新赋予时间速度的原轨道仍有固定 $y$，所以这不是原轨道的重新参数化。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解。** 逐项微分，
$$
d\beta=dv\wedge du+(1+e^u)\,du\wedge dv=e^u\,du\wedge dv.
$$
所以 $\beta\wedge d\beta=e^u\,dt\wedge du\wedge dv$ 非零，而 $\beta(\partial_t)=1$、$\iota_{\partial_t}d\beta=0$，故 $R_\beta=\partial_t$。取
$$
x=u,\qquad y=e^u v,\qquad z=t+(u+e^u)v .
$$
计算
$$
dz-y\,dx=dt+\bigl((1+e^u)v-e^uv\bigr)\,du+(u+e^u)\,dv=\beta.
$$
这组变量的逆为 $u=x,\ v=e^{-x}y,\ t=z-(x+e^x)e^{-x}y$，两边都光滑，代入即可逐项恢复原坐标；因此不只是形式上相等，而是真正的坐标变换。$x,y$ 都与 $t$ 无关且 $\partial_t z=1$，故新坐标中 Reeb 场为 $\partial_z$。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解。** 由拉回定义，$\beta(\psi_*R_{\widehat\alpha})=\widehat\alpha(R_{\widehat\alpha})=1$。对目标的任意切向量 $v$，因为 $d\psi$ 可逆，可写 $v=d\psi(w)$。于是
$$
d\beta(\psi_*R_{\widehat\alpha},v)=(\psi^*d\beta)(R_{\widehat\alpha},w)
=d\widehat\alpha(R_{\widehat\alpha},w)=0.
$$
这两式和唯一性给 $\psi_*R_{\widehat\alpha}=R_\beta$。

在例中，以 $(X,Y,Z)=(x,e^z y,e^z)$ 作目标坐标，有 $\psi^*(dZ-Y\,dX)=e^z(dz-y\,dx)$。所以 $\widehat\alpha=e^z\alpha$，而 $R_\alpha=\partial_z$ 的推前是 $Y\partial_Y+Z\partial_Z$，并非目标标准形式的 Reeb 场 $\partial_Z$。正确的源场是 $R_{\widehat\alpha}$。也可用 (3.3) 复核：在 $\xi$ 上 $dz=y\,dx$，故 $e^{-2z}d(e^z)|_\xi=e^{-z}y\,dx|_\xi$，得到 $R_{\widehat\alpha}=e^{-z}(\partial_z-y\partial_y)$。推前时 $\partial_z$ 给 $Y\partial_Y+Z\partial_Z$，$y\partial_y$ 给 $Y\partial_Y$，相减再乘 $e^{-z}=Z^{-1}$ 恰得 $\partial_Z$。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解。** 在位置 $q$ 处，有 $\alpha_q(v)=\tfrac12\langle Jq,v\rangle$、$d\alpha_q(v,w)=\langle Jv,w\rangle$。球面切空间是 $q^\perp$，$Jq$ 在其中，且 $\alpha_q(Jq)=1/2$。球面上 $\ker\alpha_q$ 是与 $q,Jq$ 都正交的子空间。它在 $J$ 下不变：$J$ 正交且转置是 $-J$，故 $v$ 与 $q,Jq$ 正交时 $Jv$ 也如此。对每个非零 $v$ 在此核中，$d\alpha_q(v,Jv)=\|v\|^2>0$，说明二形式在核上非退化。由命题 3.1，限制形式确为接触形式。

取 $R(q)=2Jq$，则 $\alpha_q(R)=1$，对每个 $w\in q^\perp$ 有 $d\alpha_q(R,w)=-2\langle q,w\rangle=0$，故 $R$ 是 Reeb 场。解 $\dot q=2Jq$ 得 $\phi_t(q)=e^{2it}q$。因为每个球面点至少有一个复坐标非零，$\phi_t(q)=q$ 当且仅当 $e^{2it}=1$，所以每条轨道的最小正周期都是 $\pi$。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解。** 代入 (4.7) 得
$$
X_x=\partial_y+x\partial_z,\qquad X_y=-\partial_x.
$$
从 $(x_0,y_0,z_0)$ 出发，第一场的流是 $(x_0,y_0+t,z_0+x_0t)$，第二场的流是 $(x_0-t,y_0,z_0)$。由于 $-\partial_x$ 作用到 $X_x$ 的 $\partial_z$ 系数给 $-1$，反过来作用到 $X_y$ 的常系数为零，故 $[X_x,X_y]=\partial_z$，于是 $\{x,y\}_\alpha=\alpha(\partial_z)=1$。这也和 $X_x(y)-yR(x)=1$ 相符。最后 $R(z)=1$，所以 $\{z,1\}_\alpha=-R(z)=-1$；也可用 $X_1=\partial_z$ 和例题 4.3 的 $X_z$，有 $[X_z,X_1]=-\partial_z$，得到同样的符号。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解。** 在 $t=0$ 求导，生成元为 $X=x\partial_x+y\partial_y+2z\partial_z$，所以 $\alpha(X)=2z-xy=:H$。对照 (4.7) 可直接验证 $X=X_H$。同时
$$
\phi_t^*(dz-y\,dx)=e^{2t}dz-(e^t y)d(e^t x)=e^{2t}\alpha.
$$
因此它的辛化提升为 $(r,x,y,z)\mapsto(e^{-2t}r,e^t x,e^t y,e^{2t}z)$；相应辛 Hamilton 函数按约定是 $-r(2z-xy)$。

由 $R(H)=2$ 和 (4.6)（$n=1$），得到 $\mathcal L_X\nu=4\nu$，于是 $\phi_t^*\nu=e^{4t}\nu$。另一方面 $\nu=dx\wedge dy\wedge dz$，坐标变换的雅可比行列式是 $e^t e^t e^{2t}=e^{4t}$，给同一个体积比例。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解。** 此处 $H_x=H_z=0,\ H_y=p'(y)$，所以
$$
X_H=-p'(y)\partial_x+\bigl(p(y)-yp'(y)\bigr)\partial_z.
$$
沿轨道 $y=y_0$ 恒定，另两分量的速度也恒定，故
$$
\phi_t(x_0,y_0,z_0)=
\bigl(x_0-tp'(y_0),\ y_0,\ z_0+t[p(y_0)-y_0p'(y_0)]\bigr).
$$
每个出发点的两个速度系数都是有限实数，所以这个公式对一切实时间存在，不需假设 $p'$ 全局有界。由于 $R(H)=\partial_zH=0$，按 (4.4) 流严格保持 $\alpha$。由定理 4.5，辛 Hamilton 函数是 $-r p(y)$，并且提升时 $\dot r=-rR(H)=0$，故尺度不变。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解。** $\phi_*X_H$ 的流与原流由 $\phi$ 共轭。因为 $\phi$ 及其逆都是接触微分同胚，共轭后的流保接触平面与余定向，故推前场也是接触向量场。在点 $\phi(p)$ 计算其 Hamilton 函数：
$$
\alpha_{\phi(p)}\bigl((\phi_*X_H)_{\phi(p)}\bigr)
=(\phi^*\alpha)_p(X_H(p))=e^{g(p)}H(p).
$$
这正是 $K=(e^gH)\circ\phi^{-1}$，由定理 4.2 的唯一性知 $\phi_*X_H=X_K$。

给定的缩放满足 $\phi^*(dz-y\,dx)=a(dz-y\,dx)$，故 $e^g=a$。对 $H=x$，练习 4.1 的 $X_H=\partial_y+x\partial_z$ 推前成 $a\,\partial_Y+a X\,\partial_Z$，其中 $(X,Y,Z)=(x,ay,az)$ 是目标坐标。另一方面，由第一坐标不变，$K=aX$，代入目标中的 (4.7) 得 $X_K=a\,\partial_Y+a X\,\partial_Z$，确实相等。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解。** 新坐标满足 $Q>0$，其逆为 $r=Q,\ y=-P/Q$。由定义，
$$
\lambda=Q\,dz+P\,dx,\qquad
\omega=dQ\wedge dz+dP\wedge dx .
$$
当 $H=xz$ 时，定理 4.5 给 $K=-Qxz$。计算 $\iota_{\dot\gamma}\omega=\dot Q\,dz-\dot z\,dQ+\dot P\,dx-\dot x\,dP$，与
$$
dK=-Qz\,dx-Qx\,dz-xz\,dQ
$$
比较系数，得到 $\dot x=0,\ \dot z=xz,\ \dot P=-Qz,\ \dot Q=-Qx$。因此 $\dot r=-rx$，又由 $-r y=P$ 得 $-\dot r\,y-r\dot y=-r z$，即 $\dot y=z+xy$。直接用 (4.7)，有 $H_y=0,H_x=z,H_z=x$，所以底面的三个速度是 $0,z+xy,xz$；由 (4.11) 的尺度速度为 $-rx$，两边一致。此处 $dP\wedge dx$ 的因子顺序与常见的 $dx\wedge dP$ 相反，因此不能跳过收缩比较而套用未核对符号的坐标公式。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解答。** 由命题 5.1，方程是 $dh=(c+a\cos q)\,dq$。若 $h$ 周期，则沿 $0\le q\le2\pi$ 积分给 $0=2\pi c$，所以 $c=0$。反过来 $c=0$ 时，$h(q)=a\sin q+C$ 对任意常数 $C$ 均可；任意两个解的差导数为零，在连通圆上必为常数，所以没有别的解。

真开弧可选不绕回的实坐标 $q$，其上 $cq+a\sin q+C$ 总是一个原函数。若 $c\ne0$，将这个函数在覆盖空间延一周会多出 $2\pi c$，这正是局部公式不能拼成圆上的全局高度的原因。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解答。** Reeb 流固定 $(x,y,p_x,p_y)$，只增加高度。因此弦的底点须满足 $df=dh$。差 $f-h=x(y-1)-2$ 的微分为 $(y-1)\,dx+x\,dy$，故只在 $(0,1)$ 可行。该点 $df=dh=dx+2\,dy$，而 $f=1,\ h=3$，所以唯一的正时间弦是固定底点和余切坐标、从 $z=1$ 到 $z=3$ 的时间 $2$ 的线段。它不是交点；其他底点的斜率不相同，故两张喷流图不相交。

在余切丛中两张投影图在 $(0,1;1,2)$ 相交。以底坐标和余切坐标分解一个切向量，两图的切空间分别是 $u\mapsto(u,D^2f\,u)$ 与 $u\mapsto(u,D^2h\,u)$ 的像。公共向量要求 $(D^2f-D^2h)u=0$，而这个差是
$$
\begin{pmatrix}0&1\\1&0\end{pmatrix},
$$
可逆。交为零且两图各二维，所以它们的切空间张成整个四维空间，交点横截。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解答。** $\omega(\partial_{x_i},e_j)=\delta_{ij}$，所以 $e_1,e_2$ 是对偶基 $dx_1,dx_2$ 的初始逆像。$\omega(e_1,e_2)=a$，因此引理中的修正是 $b_1=-(a/2)\partial_{x_2}$ 和 $b_2=(a/2)\partial_{x_1}$。得到
$$
c_1=\partial_{p_1}+\tfrac a2\partial_{x_2},
\qquad
c_2=\partial_{p_2}+\tfrac a2\partial_{x_1}.
$$
给 $e_j$ 加一个 $V$ 向量不改变混合配对。直接展开，
$\omega(c_1,c_2)=-(a/2)+(a/2)=0$；
对角自配对由交替性为零。$c_1,c_2$ 的竖直投影仍是两根标准基向量，故它们的张成空间是 $V$ 的各向同性补。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解答。** 有 $d\beta_s=dx\wedge(dp+s\,dz)$，故 $\beta_s\wedge d\beta_s=dz\wedge dx\wedge dp$，对每个 $s$ 均非零。$x$ 轴的 $p=z=0$，其切向量 $\partial_x$ 被 $\beta_s$ 消掉，所以它是公共 Legendrian。这里 $\dot\beta_s=-z\,dx$，取 $Y_s=-z\,\partial_p$，则 $\beta_s(Y_s)=0$ 且
$$
\iota_{Y_s}d\beta_s=z\,dx=-\dot\beta_s.
$$
因此它就是 (5.7) 的唯一解；本例的等式在全切空间上都成立，所以比例变化率 $k_s=0$。

微分方程给 $x,z$ 都恒定，而 $p$ 以速度 $-z$ 变化。因此 $\varphi_s(x,p,z)=(x,p-s z,z)$，直接代回 $\varphi_s^*\beta_s=dz-(p-s z+s z)\,dx=\beta_0$。比例恒为 $1$，不是只在零截面上等于 $1$。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 解答。** $\widehat\psi$ 的逆由 $\widehat{\psi^{-1}}$ 给出，且它不改变 $z$。对模型点的切向量 $v$，其底点投影经推前变为 $d\psi_q\,d\pi(v)$，新的余切向量作用其上得到
$$
\bigl(p\circ(d\psi_q)^{-1}\bigr)\bigl(d\psi_q\,d\pi(v)\bigr)=p(d\pi(v)).
$$
因此 $\widehat\psi^*\theta=\theta$，从而严格保持 $\beta_0$。若 $q'=\psi(q)$，导数链式法则给 $df_q\circ(d\psi_q)^{-1}=d(f\circ\psi^{-1})_{q'}$，高度也变为 $(f\circ\psi^{-1})(q')$，所以 $\widehat\psi(j^1f)=j^1(f\circ\psi^{-1})$，这里的等号表示子流形相同。

对任意 $(q',p',z)$，先取 $\widehat\psi^{-1}$ 得 $(q,p'\circ d\psi_q,z)$，再加 $df_q$ 和 $f(q)$，最后取 $\widehat\psi$，余切增量恰为 $d(f\circ\psi^{-1})_{q'}$，高度增量为 $(f\circ\psi^{-1})(q')$。故
$$
\widehat\psi\circ T_f\circ\widehat\psi^{-1}=T_{f\circ\psi^{-1}}.
$$
喷流图、平移规则和接触形式都随底坐标按同一链式法则变换，不依赖碰巧选中的坐标式。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 解答。** 在 $\mathbb C^2\setminus\{0\}$ 的极坐标 $(r,u)$ 中，$j(S^3)$ 是图 $r=\rho(u)$，所以 $j$ 是嵌入。取定义函数 $G(r,u)=r-\rho(u)$，有 $Y=\tfrac12 r\partial_r$，故 $dG(Y)=r/2>0$ 于图上，说明横截且由命题 6.1 得接触型。

在 $\lambda$ 的每个分量里代入 $x_j=\rho x_j(u),y_j=\rho y_j(u)$，含 $d\rho$ 的贡献为 $\rho(x_j(u)y_j(u)-y_j(u)x_j(u))\,d\rho=0$，其余项乘 $\rho^2$，所以 $j^*(\lambda|_\Sigma)=\rho^2\alpha_0$，其中 $\alpha_0=\lambda|_{S^3}$。$\alpha_0$ 处处非零，且 $\rho>0$，故严格保持即 $\rho\equiv1$。其他 $\rho$ 仍保持对应的余定向接触平面。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解答。** 平直度量给 $E=|p|^2/2$，在 $|p|^2=\rho^2$ 上 $dE(Y)=\rho^2$，所以 $R_\alpha$ 的底点速度为 $p/\rho^2$，$p$ 保持常数。这是以每个时刻的欧氏坐标识别余切和向量分量后的式子。记绕行位移 $D=(m\ell_x,n\ell_y)$。若在正时间 $T$ 沿此有向绕行闭合，必须有 $T p/\rho^2=D$。取范数得到 $T=\rho |D|$，再代回得到唯一的
$$
p=\rho D/|D|,\qquad
T=\rho\sqrt{m^2\ell_x^2+n^2\ell_y^2}.
$$
在该方向上，任何正返回位移都对应与 $(m,n)$ 同向成比例的整数对。因为 $m,n$ 互素，由 Bézout 恒等式比例系数必须是正整数。故列出的时间是最小正周期，且任意底点都可作为一条轨道的出发点。将有向绕行反号时，$p$ 反号而周期不变；等价的单位余切轨道的周期乘上 $\rho$ 就是本题的周期。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解答。** 第一轴圆是 $z_2=0$，第二轴圆是 $z_1=0$，最小正周期分别为 $3\pi,5\pi$。混合轨道要求 $T/(3\pi)$ 和 $T/(5\pi)$ 都是正整数，最小正时间 $T=15\pi$。这段时间内第一坐标转 $5$ 圈，第二坐标转 $3$ 圈。

当 $T=5\pi$，第二相位回到 $1$，第一相位为 $e^{2\pi i\,5/3}\ne1$。因此不动点恰是 $z_1=0$ 的第二轴圆。当 $T=30\pi$，两个相位都为 $1$，所以整个椭球面都是不动点。这是**指定时间映射**的不动点，不能理解为生成元 $R_\alpha$ 在这些点等于零。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 解答。** 第一轴圆遍历 $k$ 次的返回映射是乘 $e^{2\pi i k a/b}$ 的实平面旋转；有特征值 $1$ 正好要求 $km/n\in\mathbb Z$。由互素性，最早 $k=n$。同理第二轴圆遍历 $k$ 次的旋转角是 $2\pi k b/a$，最早为 $k=m$。相应作用量分别为 $n\pi a,m\pi b$，两数相等。写 $a=m\ell_0,\ b=n\ell_0$，则共同值为 $\pi mn\ell_0$，正是混合轨道的最小作用量。若 $a/b$ 无理，$ka/b$ 和 $kb/a$ 对任何正整数 $k$ 都不是整数，因此永远不满足这个退化条件。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 解答。** $Y$ 在边界朝外，命题 6.1 的体积收缩式表明 $\alpha\wedge d\alpha$ 与给定边界定向同号。Stokes 公式给
$$
\int_{\Sigma_{a,b}}\alpha\wedge d\alpha
=\int_{D_{a,b}} d(\lambda\wedge d\lambda)
=\int_{D_{a,b}}(d\lambda)^2.
$$
在 $(x_1,y_1,x_2,y_2)$ 的标准方向上，$(d\lambda)^2$ 是两倍欧氏四维体积形式。固定 $|z_1|=r$，$z_2$ 可取半径 $\sqrt{b(1-r^2/a)}$ 的圆盘，面积为 $\pi b(1-r^2/a)$；对 $z_1$ 平面的半径积分得到
$$
\operatorname{Vol}_4(D_{a,b})
=2\pi\int_0^{\sqrt a} r\,\pi b(1-r^2/a)\,dr
=\frac{\pi^2ab}{2}.
$$
于是所求为 $\pi^2ab=(\pi a)(\pi b)$，恰好是两条轴圆的最小作用量相乘。这个相等式来自椭球上的积分计算，没有把它当作任意接触流形上的公式。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 题解。** 写 $a=\cos z$、$b=\sin z+t\cos z$ 和 $\beta_t=-\sin z\,\mathrm dx+(\cos z-t\sin z)\,\mathrm dy$。$\alpha_t,\beta_t$ 在 $\mathrm dx,\mathrm dy$ 下的系数行列式为 $1$，且 $d\alpha_t=\mathrm dz\wedge\beta_t$，所以 $\alpha_t\wedge d\alpha_t$ 处处不为零。Reeb 条件等价于 $\mathrm dz(R_t)=0,\ \beta_t(R_t)=0,\ \alpha_t(R_t)=1$，从而
$$
R_t=(\cos z-t\sin z)\partial_x+\sin z\,\partial_y .
$$
取 $W=-b\partial_x+a\partial_y$，则 $\alpha_t(W)=0,\ \beta_t(W)=1$，所以接触平面由 $W,\partial_z$ 张成。因 $\dot\alpha_t=\cos z\,\mathrm dy$，它在 $W$ 上读为 $\cos^2z$，在 $\partial_z$ 上读为零。按 (7.3)，$d\alpha_t(X_t,W)=-\cos^2 z$，$d\alpha_t(X_t,\partial_z)=0$，故 $X_t=-\cos^2 z\,\partial_z$。比例的瞬时读数是 $\dot\alpha_t(R_t)=\sin z\cos z$。

流固定 $x,y$，且 $\dot z_t=-\cos^2z_t$。如果 $\cos z_0\ne0$，由常微分方程唯一性，轨道不能在有限时间穿过 $\cos z=0$ 的不动点。故 $\frac{\mathrm d}{\mathrm dt}\tan z_t=-1$，即 $\tan z_t=\tan z_0-t$。于是 $\sin z_t+t\cos z_t=\tan z_0\cos z_t$，拉回 $\alpha_t$ 的比例正是 $\cos z_t/\cos z_0>0$；也可微分其对数核对沿流的读数 $\sin z_t\cos z_t$。当 $\cos z_0=0$，$X_t$ 始终为零，$z_t=z_0$，接触形式在这个位置的拉回比例为一。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 题解。** 因 $\phi_t^*(e^{h_t}\alpha_t)=e^{h_t\circ\phi_t+g_t}\alpha_0$，恰在 $h_t\circ\phi_t=-g_t$ 时严格保持。因此唯一的选择是 $h_t=-g_t\circ\phi_t^{-1}$，初值为零。由命题 7.2，更换成这个正倍数代表，不改按 (7.3) 得到的横向生成场。这里严格保持的是**已经重新缩放的**形式，不是原 $\alpha_t$；除非原比例恰是 $1$，原来的 Gray 同痕只对准两个核。同一个平面场本来就允许不同的正函数倍数，选择一个适合流的倍数并未解掉固定原形式的严格拉回问题。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 题解。** 在 $U$ 上 $\xi_t=\xi_0$，而 $\dot\alpha_t=\dot b_t e^{b_t}\alpha_0$，故限制到 $\xi_t$ 为零。由 (7.3) 的唯一性，$X_t$ 在该开集上为零，每个从 $U$ 出发的点的常值轨道即其唯一轨道。于是 $\phi_t|_U=\operatorname{id}$，并且在开集内其导数也为恒等，故 $\phi_t^*\alpha_t|_U=e^{b_t}\alpha_0|_U$，给 $g_t=b_t$。若 $U=M\setminus K$，$\phi_t$ 逐点固定补集；它是双射，$K$ 的点不可能映入这个已被逐点占据的补集，同理逆映射也固定补集，因此 $\phi_t(K)=K$。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 题解。** 展开
$$
\alpha_t\wedge d\alpha_t
=\alpha\wedge d\alpha+t(\alpha\wedge d\eta+\eta\wedge d\alpha)+t^2\eta\wedge d\eta .
$$
在三维正交标架中，一形式与二形式楔积的体积系数可通过 Hodge 星写成两个同次数向量的内积，绝对值至多为两者范数的乘积。因此对 $0\le t\le1$，后面各项的总误差相对于 $\mathrm dV$ 的绝对值至多 $\varepsilon(A+B)+\varepsilon^2$。题设使 $\alpha_t\wedge d\alpha_t$ 处处严格为正，从而整个直线族接触并保有指定的接触定向。由定理 7.1，有与恒等映射同痕的微分同胚将 $\ker\alpha$ 送到 $\ker(\alpha+\eta)$，并保持余定向。这里需要小的是 $C^1$ 意义的扰动，不能只控制 $\|\eta\|_\infty$。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 题解。** 令 $\nu_0=\alpha_0\wedge d\alpha_0$ 并用它定向。缩放后体积为 $c(t)^2 e^{2t\cos y}\nu_0$，所以
$$
c(t)=\left(\frac{\int_{T^3}\nu_0}{\int_{T^3}e^{2t\cos y}\nu_0}\right)^{1/2}.
$$
$\nu_0$ 在平直环面坐标中是常系数体积形式，$\cos y$ 的积分为零，故 $c(0)=1$ 和 $c'(0)=0$。于是 $\dot\alpha_0=(\cos y)\alpha_0$。在 $z=0$ 上 $R_0=\partial_x$，取 $y=0$ 的轨道，它沿 $x$ 绕一圈的时间为 $2\pi$。沿这条轨道 $\dot\alpha_0(R_0)=1$，故其时间积分为 $2\pi$ 而不为零。由 (7.6) 的必要条件，严格同痕不存在。尽管两个常见的全局检查（核和总体积）均不变，这个局部轨道数据已阻止严格等价。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 题解。** 记新截面上的原始一形式为 $\beta_\sigma$。由 $\varphi$ 的流性质，从 $B(x)=\varphi_{\sigma(x)}(x)$ 走时间 $\tau(x)+\sigma(Px)-\sigma(x)$，到达
$$
\varphi_{\tau(x)+\sigma(Px)}(x)=\varphi_{\sigma(Px)}(P(x))=B(P(x)).
$$
因此若 $P_\sigma,\tau_\sigma$ 是对应的新分支，
$$
P_\sigma=B P B^{-1},\qquad \tau_\sigma\circ B=\tau+\sigma\circ P-\sigma .
$$
$\sigma$ 足够小使这仍是对应的正到达时间。对 $B$ 求导，额外项为 $\mathrm d\sigma(v)R$；由于 Reeb 流保 $\alpha$，得 $B^*\beta_\sigma=\beta+\mathrm d\sigma$。于是
$$
B^*(P_\sigma^*\beta_\sigma-\beta_\sigma)
=P^*(\beta+\mathrm d\sigma)-(\beta+\mathrm d\sigma)
=\mathrm d(\tau+\sigma\circ P-\sigma)=B^*\mathrm d\tau_\sigma,
$$
由 $B$ 是到新截面的微分同胚，得到新截面上的公式。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 题解。** (8.1) 表明 $P^*\beta=\beta$ 当且仅当 $\mathrm d\tau=0$；截面连通，这当且仅当 $\tau$ 常值。对迭代，逐项相消得
$$
(P^k)^*\beta-\beta
=\sum_{j=0}^{k-1}(P^j)^*(P^*\beta-\beta)
=\mathrm d\!\left(\sum_{j=0}^{k-1}\tau\circ P^j\right).
$$
从 $x=P^0(x)$ 起，第 $j$ 次截面访问到第 $j+1$ 次访问就是从 $P^j(x)$ 出发的流段，其时长为 $\tau(P^j(x))$。所以 $k$ 次返回的累计时长为同一个和。若 $P^k(x)=x$，串起来才是闭轨道的一次指定绕行；如果在此之前已经返回了 $x$，这次绕行就是重复遍历，累计时间仍按各段相加。不能拿首段时间直接乘 $k$，除非这条轨道在各访问点的返回时间相同。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 题解。** 圆盘为 $|w|^2<b$，其余坐标 $z_1=\sqrt{a(1-|w|^2/b)}$ 为正实数。因此接触形式中来自 $z_1$ 的 $x_1\,\mathrm dy_1-y_1\,\mathrm dx_1$ 项在截面上为零，只剩 $\beta=\frac12(\operatorname{Re}w\,\mathrm d\operatorname{Im}w-\operatorname{Im}w\,\mathrm d\operatorname{Re}w)$。按 (6.7)，$z_1$ 以角速率 $2/a$ 旋转，首先回到正实轴的时刻为 $\pi a$，且对每个截面点均如此。此时 $w$ 已转过 $2\pi a/b$，故
$$
\tau(w)=\pi a,\qquad P(w)=e^{2\pi i a/b}w .
$$
旋转严格保持这个圆盘原始形式，恰对应 $\mathrm d\tau=0$。圆心的线性返回是同一旋转，只有当 $a/b$ 为整数时有特征值 $1$，故其首次返回非退化恰当 $a/b\notin\mathbb Z$。某次遍历仍可能在有理比值时退化，不能只检查首次就断言所有遍历非退化。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 题解。** 由练习 8.3，原第一轴圆在周期 $\pi a$ 非退化；定理 8.3 给光滑的附近周期轨道族。因 $\dot\alpha_0=h\alpha$，沿原轨道的 $\dot\alpha_0(R)$ 就是 $h$。取起点为 $(\sqrt a,0)$，则 $z_1(s)=\sqrt a\,e^{2is/a}$。对于第一个 $h$，沿圆周读数为 $\cos^2(2s/a)$，(8.3) 得
$$
T'_0=\int_0^{\pi a}\cos^2(2s/a)\,\mathrm ds=\frac{\pi a}{2}.
$$
换成第二个 $h$ 后，被积函数是 $\cos(2s/a)$，一整周期的积分为零，故 $T'_0=0$。零导数只表示该参数处没有一阶周期变化，不断言较大扰动时周期完全不动。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 题解。** $P$ 保持 $\mathrm d\beta=\mathrm dI\wedge\mathrm d\theta$，因为 $I$ 仅加一个常数。但
$$
P^*\beta-\beta=\ell\,\mathrm d\theta,
$$
沿任一固定 $I$ 的角方向闭环积分为 $2\pi\ell\ne0$，故它不是恰当形式。若这是整个截面上的 Reeb 返回，(8.1) 要求它等于 $\mathrm d\tau$，闭环积分必须为零，矛盾。改用 $\widetilde\beta=\beta+\mathrm d\sigma$ 时，差仅额外加上 $\mathrm d(\sigma\circ P-\sigma)$，这项闭环积分为零。所以这种更换原始形式不能消除障碍。这个例子区分了“保辛二形式”与“原始一形式的改变量恰当”两个条件。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**解。** 在平凡丛上，$a-\mathrm d\theta$ 在 $\partial_\theta$ 上取零且不变，故它就是 $\pi^*A$，其中 $A$ 是一份任意底面一形式。反过来 $\mathrm d\theta+\pi^*A$ 显然满足两条联络条件。曲率是 $\mathrm dA$。若 $B^{2n}$ 闭、连通，$n\ge1$，且 $\omega=\mathrm dA$ 非退化，则
$$
\omega^n=\mathrm d(A\wedge\omega^{n-1}).
$$
按辛体积定向，左边积分严格为正；右边积分由 Stokes 定理为零，矛盾。因而对这类闭底面，产生辛曲率的圆丛必须非平凡。非紧底面没有这个闭流形的积分障碍，零维底面也不在论证里。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**解。** 曲率保持为 $\omega$，因为只加了 $\mathrm d\eta=0$。沿闭路配对两份水平提升，角速度相差 $-\eta(\dot\gamma)$；局部平凡化的角修正对两份提升相同，故把贡献沿整条路累积，得新旧群元素之比 $\exp(-i\oint_\gamma\eta)$。对环面闭路，取到覆盖空间 $\mathbb R^2$ 的提升，端点差 $(p,q)$，积分为 $bp+cq$。所求相对相位就是 $\exp[-i(bp+cq)]$。对所有闭路都为 $1$ 当且仅当 $b,c$ 各在 $2\pi\mathbb Z$：充分性直接代入，必要性取两个坐标环。恰当性却需要 $b=c=0$，因为 $\mathrm d\sigma$ 在任意闭路的积分为零。因此非零的 $2\pi\,\mathrm dx$ 已是保持全部群值相位、但并不恰当的例子。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**解。** 在有限图，$x\,\mathrm dy-y\,\mathrm dx=R^2\mathrm dt$，故绕行的角差为 $-2\pi R^2/(1+R^2)$，群元素为其 $i$ 倍的指数。圆盘内将 (9.3) 积分，得
$$
2\pi\int_0^R\frac{2\rho}{(1+\rho^2)^2}\,\mathrm d\rho
=\frac{2\pi R^2}{1+R^2},
$$
由 (9.2) 给同一个答案。若 $R>0$，在另一图 $w'=1/w=R^{-1}e^{-it}$，沿这条路有 $A'=-\mathrm dt/(1+R^2)$，因此角差为 $2\pi/(1+R^2)$。它同前一角差仅相差 $2\pi$，群元素不变。$R=0$ 时路是常值，群元素为恒等，无需第二张图。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**解。** 记有限覆盖为 $q:S^3\to P_m$。有限纤维旋转严格保持 $a$，由覆盖的局部逆得到 $q^*\bar a=a$。同理 $q_*R_a=R_{\bar a}$；原流转过 $2\pi/m$ 就第一次回到同一商点，故 $\bar a$ 的 Reeb 最小周期为 $2\pi/m$。归一化是 $a_m=m\bar a$：它的 Reeb 场是 $R_{\bar a}/m$，于是周期变成 $2\pi$。因此 $P_m$ 底面仍为同一个 $\mathbb CP^1$，归一化曲率变为 $m\omega$，其积分 $2\pi m$。用例题末尾体积公式
$$
\int_{P_m}a_m\wedge\mathrm da_m=4\pi^2m.
$$
也可从 $q^*(a_m\wedge\mathrm da_m)=m^2a\wedge\mathrm da$，再除以覆盖度 $m$，得到同一数值。这区分了直接下沉的形式与为了圆角而归一化的形式。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**解。** 记两粘合为 $T_x,T_y$。在 $T_x$ 下，$\mathrm d\theta$ 多出 $-2\pi k\,\mathrm dy$，而 $2\pi kx\,\mathrm dy$ 多出 $2\pi k\,\mathrm dy$，正好相消；$T_y$ 下两项都不变。两种次序的末角分别为 $\theta-2\pi k(y+1)$ 和 $\theta-2\pi ky$，正差一个整周倍数，故在 $\mathbb T$ 上相等。这给一个 $\mathbb Z^2$ 作用，底面是整格平移，所以自由适当；在小于一个格距的局部图中，选出唯一的底面提升便给局部主丛平凡化。两粘合与竖直圆平移交换，且不额外识别同一底面提升处的角，这是主圆丛。其曲率 $\omega=2\pi k\,\mathrm dx\wedge\mathrm dy$ 对 $k\ne0$ 非退化，故 $a$ 确接触。在通常 $\mathrm dx\wedge\mathrm dy$ 定向下总积分 $2\pi k$（若改取由 $\omega$ 给的定向则是 $2\pi|k|$）。非整数时粘合在交界的两种次序角度不同，不能定义所声称的 $\mathbb Z^2$ 主丛；这也与命题 9.3 的积分障碍一致。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**解。** 基本场为 $\partial_\theta$，所以 $J=-p_\theta$，零层就是 $p_\theta=0$。作用只转动 $\theta$，在零层商去这一坐标，留下 $(q,\zeta,z)\in T^*Q\times\mathbb R=J^1Q$，其中 $\zeta$ 是 $q$ 的余切向量。零层上 $i^*\alpha=\mathrm dz-\lambda_Q$，正是商的喷流接触形式的拉回。因为它在 $\partial_z$ 取 $1$，而 $\mathrm d\lambda_Q$ 没有 $\mathrm dz$ 分量，约化 Reeb 是 $\partial_z$，也正是原来的 $\partial_z$ 投影所得。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**解。** 对坐标 $z_\ell$ 上的权重 $m_\ell$，基本速度为 $im_\ell z_\ell$，标准形式的读数是 $\sum_\ell m_\ell|z_\ell|^2$。权重 $(1,1)$ 给 $J=1$，故零层空；这个群方向就是原 Reeb 方向，形式绝不在其上取零。权重 $(1,-1)$ 的零层为 $|z_0|=|z_1|=1/\sqrt2$，写 $z_\ell=e^{i\theta_\ell}/\sqrt2$。作用把二角改为 $\theta_0+t,\theta_1-t$，以 $\varphi=\theta_0+\theta_1\bmod2\pi$ 标记商圆；同一和角的两点可以用相位差互相送达。原形式限制为 $\tfrac12(\mathrm d\theta_0+\mathrm d\theta_1)$，故 $\alpha_{\rm red}=\tfrac12\,\mathrm d\varphi$。维数一时 $\mathrm d\alpha_{\rm red}=0$，Reeb 方程只要求取值 $1$，所以 $R=2\partial_\varphi$，最小周期 $\pi$。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**解。** 动量为 $J=|z_1|^2+2|z_2|^2-2|z_3|^2$。由于三个权重都非零且球面点至少一个坐标非零，基本场处处非零；零层上它还在接触平面之中。因此由 $\mathrm dJ=-\iota_{A_M}\mathrm d\alpha$ 和接触平面上的非退化性，$\mathrm dJ\ne0$。零层上必有 $z_3\ne0$（否则其余坐标也为零）。若 $z_1\ne0$，固定点要求 $e^{it}=1$，稳定子平凡，例如 $|z_1|^2=2/3,|z_3|^2=1/3,z_2=0$。若 $z_1=0$，必有 $|z_2|=|z_3|=1/\sqrt2$，稳定子由 $e^{2it}=1$ 决定，是二元群。正则性只检测 Lie 代数里是否有无穷小固定方向，看不见这样的有限稳定子，所以不能由 $\mathrm dJ\ne0$ 就调用自由作用的光滑约化定理。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**解。** 原 Reeb 是 $\partial_t$，$G$ 的动量是 $J=-p$。先接触约化，置 $p=0$ 并去掉 $\theta$，所得为 $\mathbb T_t\times\mathbb R^2$，形式 $\mathrm dt+x\,\mathrm dy$。其 Reeb 圆仍转动 $t$，商为 $\mathbb R^2$，曲率为 $\mathrm dx\wedge\mathrm dy$。若先商原 Reeb 圆，底面是 $T^*\mathbb T_\theta\times\mathbb R^2$，辛形式 $-\mathrm dp\wedge\mathrm d\theta+\mathrm dx\wedge\mathrm dy$；底面读数为 $-p$，按本书辛约定的 Hamilton 函数是 $p$，直接收缩 $\partial_\theta$ 可核对。仍置 $p=0$，再商 $\theta$，留下同样的 $\mathbb R^2$ 与 $\mathrm dx\wedge\mathrm dy$；相应的上层 $\mathbb T_t$ 联络正是 $\mathrm dt+x\,\mathrm dy$。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**解。** 原两份动量读数相差 $f>0$，所以零集不变；在零层上 $f$ 沿轨道常值，故下沉为 $\bar f$，且新接触形式就是 $\bar f\alpha_{\rm red}$。两份约化辛化之间取
$$
(r,[p])\longmapsto\bigl(r/\bar f([p]),[p]\bigr).
$$
目标的尺度一形式拉回为 $(r/\bar f)\bar f\alpha_{\rm red}=r\alpha_{\rm red}$，外微分亦保持。原空间中的同类映射是 $(r,p)\mapsto(r/f(p),p)$，因为 $f$ 不变而与 $G$ 作用交换。它把 $\{r>0,\ J(p)=0\}$ 映到同一集合，所以取商后恰得上式。若不改变尺度，虽然接触分布相同，尺度一形式一般不会保持。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**练习 11.1 题解。** $\omega=\sum_{j=1}^2 dx_j\wedge dy_j$，直接收缩得 $Y=\tfrac12\sum_j(x_j\partial_{x_j}+y_j\partial_{y_j})$。球面上 $Y$ 指外，故接触定向与外向边界定向一致。辛体积形式 $\omega^2/2$ 是欧氏正体积形式。按第一复坐标的半径 $r$ 切片，另一复坐标的圆盘面积为 $\pi(R^2-r^2)$，所以
$$
\operatorname{Vol}_\omega(B_R^4)
=2\pi^2\int_0^R r(R^2-r^2)\,dr=\frac{\pi^2 R^4}{2}.
$$
式 (11.2) 给 $\int_{\partial B_R^4}\alpha\wedge d\alpha=\pi^2R^4$，这也等于对球内的 $\omega^2$ 积分。$Y$ 的时间 $s$ 将半径乘 $e^{s/2}$，相应接触体积乘 $e^{2s}$，与 $R^4$ 的缩放相符。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**练习 11.2 题解。** $\omega=e^s(ds\wedge\alpha+d\alpha)$，收缩 $\partial_s$ 给 $e^s\alpha$，故 $Y=\partial_s$。$s=b$ 指外为正端，$s=a$ 指内为负端。因为 $(ds\wedge\alpha)^2=0$、$(d\alpha)^n=0$（后者拉回自 $2n-1$ 维的 $M$），有
$$
\omega^n=n e^{ns}\,ds\wedge\alpha\wedge(d\alpha)^{n-1}.
$$
直接积分除以 $n!$ 得
$$
\operatorname{Vol}_\omega=\frac{e^{nb}-e^{na}}{n!}\operatorname{Vol}_\alpha(M).
$$
两端形式分别是 $e^b\alpha,e^a\alpha$，接触体积分别乘 $e^{nb},e^{na}$，故式 (11.2) 也给同一结果。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**练习 11.3 题解。** 将 $W_2$ 上的 $\lambda_2$ 换成 $c^{-1}\lambda_2$，则边界拉回变为 $c^{-1}\psi^*\alpha_{2,-}=\alpha_{1,+}$，可用命题 11.2。因为 $\iota_{Y_2}d(c^{-1}\lambda_2)=c^{-1}\lambda_2$，同一个 $Y_2$ 仍满足唯一性方程，因此出入方向不变。辛形式乘 $c^{-1}$、体积乘 $c^{-n}$；$W_2$ 其他边界接触形式也全部乘 $c^{-1}$，接触超平面不变。若比例是变化的函数，单一常数缩放不能普遍消掉它。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**练习 11.4 题解。** 假设 $\omega=d\lambda$ 是辛形式，按 $\omega^n$ 给 $2n$ 维流形（$n\ge1$）定向，则 $\omega^n$ 是处处正的体积形式，非空紧流形的积分严格为正。但 $\omega^n=d(\lambda\wedge\omega^{n-1})$，Stokes 在无边界情形给积分零，矛盾。若有边界，外面积分可变成非零的边界积分；若流形非紧，也不能直接对全空间调用这个紧流形的 Stokes 结论。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**练习 11.5 题解。** 在余切单位球丛记 $\alpha_1=(p\,dq)|_{|p|=1}$。映射 $(r,q,u)\mapsto(q,ru)$（$|u|=1$）的拉回原始形式为 $r\alpha_1$；在半径 $r_i$ 附近取 $s=\log(r/r_i)$，就是 $e^s(r_i\alpha_1)$。外球面 $r=r_2$ 是正边界，内球面 $r=r_1$ 是负边界，因为 $Y=r\partial_r$ 始终朝半径增加方向。零截面不是这种余切球面：当 $\dim Q>1$ 它余维大于一；即使 $\dim Q=1$，它也不是两侧夹层径向领圈的负端，因为 $Y$ 沿其为零、$\lambda$ 限制为零，失去接触型边界条件。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 题解。** 标准复结构下 $u$ 全纯，面积密度为 $|u'(z)|^2=m^2|z|^{2m-2}$，所以极坐标积分给 $2\pi m^2\int_0^1 r^{2m-1}dr=m\pi$。边界上 $u(e^{it})=e^{imt}$，$\lambda|_{S^1}=\tfrac12\,d\theta$，拉回为 $(m/2)dt$，所以边界积分也是 $m\pi$。边界虽然在 Lagrange 单位圆上，但单位圆的 $\lambda$ 环量为 $\pi\ne0$，并非精确 Lagrange，因此命题 12.1 的假设不成立。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 题解。** 两交点为 $p_L=(-1,0)$、$p_R=(1,0)$。$L_0$ 上可取 $F_0=0$；在 $L_1$ 上 $\lambda=(x^2-1)dx$，取 $F_1=x^3/3-x$。因此 $\mathcal A(p_L)=-2/3$，$\mathcal A(p_R)=2/3$。若非常值条带存在，作用量必须增加，所以只能以 $p_L$ 为负端、$p_R$ 为正端，能量为 $4/3$。曲线夹出的区域面积为 $\int_{-1}^1(1-x^2)dx=4/3$，与能量一致。这只是面积核对，不从中推出条带存在。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 题解。** 用 $F_i'=F_i+H|_{L_i}$，即可使 $(\lambda+dH)|_{L_i}=dF_i'$。在同一交点，两个 $H(p)$ 在 $F_0'-F_1'$ 中抵消，所以作用量本身都不变；若又改选原始函数的常数，则只发生各连通分支的相应平移，同一条带的端点差仍不变。外微分依然是 $\omega$，对相同 $J$，能量密度不变；用 Stokes 表述时，附加的 $dH$ 在矩形闭边界上的积分也为零。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 题解。** 第 $i$ 段贡献 $E_i=\mathcal A(p_i)-\mathcal A(p_{i-1})$。相加时所有中间作用量抵消，总能量等于 $\mathcal A(p_k)-\mathcal A(p_0)$。若端点相同，总量为零；每个 $E_i$ 非负，所以每个都为零，式 (12.2) 迫使各段常值。这也说明只要其中一段非常值，整个有限首尾相接链便不可能回到原交点。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 题解。** $df=-2\sin\theta\,d\theta$，故两图的交点在 $\theta=0,\pi$。相应 $f$ 值为 $2,-2$，作用量为 $-2,2$。从 $\pi$ 到 $0$ 的条带会有能量 $-4$，不可能；从同一点到自身的能量零，只能常值。若从 $0$ 到 $\pi$，恒等式要求能量 $4$，符号允许，但不证明存在，需要另分析所用 $J$ 和方程。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**解。** 由 $z'=yx'$，一周的高度增量是
$$
\int_0^{2\pi}\sin t\,(-\sin t)\,dt=-\pi .
$$
加一个初高只平移全条提升，高度总增量不变。反向走给相反的积分 $+\pi$，仍不是零。因此两种取向都没有闭的 Legendrian 提升。这里平面圆的正则性不是问题，障碍在于一周的积分不为零。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**解。** 从 $z'=ab\sin(2t)\cos t=2ab\sin t\cos^2t$ 得
$$
z(t)=\tfrac{2ab}{3}(1-\cos^3t).
$$
一周闭合；因为非零的两个缩放因子不改变投影有几个双点，唯一双点仍对应 $0,\pi$，高度差 $z(\pi)-z(0)=4ab/3$ 非零。两支切向依次为 $(a,2b),(-a,2b)$。若 $ab>0$，高支在 $\pi$，高低顺序行列式为 $-4ab<0$；若 $ab<0$，高支换到 $0$，行列式为 $4ab<0$。所以无论哪一侧更高，$\operatorname{tb}=-1$。速度图从 $(\cos t,2\cos 2t)$ 经过一个可逆对角线性变换得到，方向映射的绕数最多变号，而原绕数为零，故 $\operatorname{rot}=0$。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**解。** 记新坐标为 $(\tilde x,\tilde y,\tilde z)$，则
$$
d\tilde z-\tilde y\,d\tilde x
=dz+cx\,dx-(y+cx)\,dx=dz-y\,dx.
$$
投影经行列式为一的线性斜切 $(x,y)\mapsto(x,y+cx)$。因此双点和横截性不变，双点的两支有相同 $x$，所增加的高度 $\tfrac c2x^2$ 也相同，以上下顺序写的行列式保持符号。公式 (13.3) 给相同的 $\operatorname{tb}$。速度经同一斜切，由斜切参数从 $0$ 到 $c$ 的连续族始终保持非零，(13.2) 的绕数也不变；这项不要求投影的双点泛型。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**解。** 反转参数时，切向变成原切向沿反向参数读出后再乘 $-1$；反向参数使方向绕数反号，后乘固定的 $-1$ 不改变绕数。链绕数不变：沿反向参数所用 $V$ 也反向，但 $V$ 到 $-V$ 可在法平面的非零方向中相连；反转链绕数的两个分量的定向也不改变数值。

映射 $(x,y,z)\mapsto(x,-y,-z)$ 把 $\alpha$ 拉回为 $-\alpha$，因此保持接触平面而反转平面定向。在 Lagrange 平面它翻转 $y$，故 $\operatorname{rot}$ 同样反号。若用泛型投影来看，$z$ 反向使高低互换，$y$ 反向又使二维行列式反号，两次抵消，$\operatorname{tb}$ 保持不变。不要求泛型时，这个结论也由它保持三维环境定向并将接触推开变成一个合格的接触推开得到。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**解。** 高度导数是 $\sin(2t)\cos t+\lambda\sin(4t)\cos t$，它们都是频率非零的正弦项之和，一周积分为零，故有闭提升。若平面速度为零，必有 $\cos t=0$；在这两点 $y'=-2+4\lambda\ne0$，故投影是浸入。两个不同参数有相同的 $x$ 时按 $t$ 与 $\pi-t$ 配对，对应的 $y$ 互为相反数。因此双点要有
$$
0=y(t)=\sin(2t)(1+2\lambda\cos(2t)).
$$
括号在该参数范围内严格为正，零点只有 $0,\pi/2,\pi,3\pi/2$，其中只有 $0,\pi$ 是两个不同参数的一对。其高度差为
$$
\int_0^\pi y(t)\cos t\,dt=\frac43+\frac{8\lambda}{15}>0.
$$
提升因此是嵌入，且 $\pi$ 是高支。高、低切向为 $(-1,2+4\lambda)$ 和 $(1,2+4\lambda)$；切向行列式 $-2(2+4\lambda)$ 为负，故 $\operatorname{tb}=-1$。把 $\lambda$ 连到零期间速度不消失，方向绕数不变，因此 $\operatorname{rot}=0$。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**解。** 在所给法标架中 $V_k$ 的方向是 $(\cos kt,\sin kt)$，绕数为 $k$。该法标架的第一根 $-e_r$ 推出平面内侧同心圆，链绕数为零，所以引理 14.1 给 $\operatorname{lk}(\gamma,\gamma_{V_k})=k$。原结的自链绕数却按接触平面场 $X$（或一个延伸至跨曲面的无零接触截面）定义，例 14.4 算出它为 $-1$。因此这组任意法场的推开并不必给自链绕数，数值仅在 $k=-1$ 时与它相合。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**解。** 由于 $(x,y)$ 仍是圆周参数，空间曲线始终嵌入。由对称接触形式，
$$
\alpha(\dot\gamma)=An\cos(nt)+\tfrac12 r^2 .
$$
当 $n\ge1$，$\cos(nt)$ 取到 $\pm1$，因此处处严格为正当且仅当 $|A|n<r^2/2$；达到等号会在某些点失去横截性。满足严格条件时，$A$ 连续缩到零的全过程都满足该条件，构成正横截同位，故自链绕数等于平面圆的 $-1$。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**解。** 在八字例中已算出 $\operatorname{tb}=-1$、$\operatorname{rot}=0$，故两个方向对应的正横截推开都具有 $\operatorname{sl}=-1$。在原参数下，$T=\cos t\,X+2\cos(2t)\,Y$，因此式 (14.2) 的系数为
$$
\|T\|_\xi^2=\cos^2t+4\cos^2(2t).
$$
若 $\cos t=0$，则 $\cos(2t)=-1$；所以两项不会同时为零。该连续函数在圆上有正的最小值，因此充分小的正推开使整条曲线同时正横截，而不只是解决双点附近的正性。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**解。** $\gamma$ 正横截，使从正向接触平面到法商的投影是保向同构。于是相对于法标架 $([X],[Y])$，$[W_k]$ 的方向绕数就是 $k$。引理 14.1 说明推开链绕数是 $\operatorname{sl}(\gamma)+k$。若 $W_k$ 延伸到一张定向 Seifert 曲面上的无零接触场，其在全局标架 $(X,Y)$ 中的方向就给出曲面到单位圆的映射。曲面边界在自身的一次同调中为零，所以其像的绕数也必须为零，迫使 $k=0$。反过来 $k=0$ 时，$W_0=X$ 本来就定义在整个空间上，无零延伸成立。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**解。** 将两条结按顺序记为 $\gamma_1,\gamma_2$。由式 (14.3)，它们的正推开之差是
$$
\operatorname{sl}(T_+(\gamma_1))-\operatorname{sl}(T_+(\gamma_2))
=-\bigl(\operatorname{rot}(\gamma_1)-\operatorname{rot}(\gamma_2)\bigr).
$$
按题设不为零，故不可能正横截同位。两条原曲线都反向后，$\operatorname{tb}$ 不变，两个旋转数各反号，所求差也反号，仍不为零。反过来若自链绕数相等，本章只证明了没有这一个数值障碍，并没有从相同数值构造横截同位，所以不能把判据反用。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**解。** $(f\alpha)\wedge d(f\alpha)=f^2\alpha\wedge d\alpha$，藏在 $df$ 中的项因出现两个 $\alpha$ 而消失。$f>0$ 使接触平面和共定向相同，$(f\alpha)(Y)=f\alpha(Y)$，所以同一个 $Y$ 的分割集和两区符号不变。曲面限制的一形式只乘以正函数，故由正面积形式确定的特征方向也不变。
若 $\mathcal L_{\partial_r}\alpha=g\alpha$，缩放后一阶系数变为 $g+\partial_r\log f$。由命题 15.2 积分，新的归一因子是 $h(x,r)f(x,0)/f(x,r)$；因此归一后的形式等于原归一形式乘以 $f(x,0)$。这是一份从底面拉回的正函数，不再随 $r$ 变。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**解。** 因 $d(a(x)\,dx)=0$，且 $a(x)\,dx\wedge du=0$，接触条件仍给 $\mathcal A=k\,dx\wedge dy$。在 $\sigma=dx\wedge dy$ 的约定下，$\iota_{A\partial_x+B\partial_y}\sigma=A\,dy-B\,dx$，所以
$$
X=\sin(kx)\partial_x-a(x)\partial_y.
$$
它只有在 $\sin(kx)=0$ 与 $a(x)=0$ 同时成立时才消失；没有奇点当且仅当所有 $x=j\pi/k\bmod 2\pi$ 处都有 $a(x)\ne0$。在分割线 $\cos(kx)=0$ 上，$X(u)=-k\sin^2(kx)=-k$，故仍从正区穿到负区。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**解。** 取 $r=z$，便有 $u=1$、$\beta=-y\,dx$，分割集为空。$\alpha\wedge d\alpha=dz\wedge dx\wedge dy$，故圆盘的正边界为逆时针方向。由 Stokes 定理，
$$
\int_{\partial\Sigma}\frac{\beta}{u}
=\int_{\Sigma}d(-y\,dx)=\int_\Sigma dx\wedge dy=\pi.
$$
也可沿单位圆令 $x=\cos t$、$y=\sin t$，直接积分 $\sin^2t$。闭曲面情形的反证依赖边界积分消失，圆盘的边界非空且这里积分严格为正，所以没有矛盾。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**解。** 该流对 $dz$ 和 $y\,dx$ 都乘以 $e^{2r}$，故仍是接触流；球面的横截性与例 15.5 相同。现在 $\alpha(Y)=2z-xy$，分割方程是 $2z=xy$。两极不在其上。沿经度 $\varphi$，代入 $xy=(R^2-z^2)\sin(2\varphi)/2$，写成
$$
\frac{z}{R^2-z^2}=\frac{\sin(2\varphi)}4,\qquad -R<z<R .
$$
左边严格递增，导数 $(R^2+z^2)/(R^2-z^2)^2$ 恒正，并且值域是全实轴。每条经线半圆的交点因此唯一，而隐函数定理说明其高度是 $\varphi$ 的光滑周期函数。经度投影把分割集微分同胚地送到整圈，所以它是一条光滑圆。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**解。** 图像的拉回把 $dr$ 变成 $df$，故 $\beta_f=\beta+u\,df$。展开
$$
u\,d\beta_f+\beta_f\wedge du
=u\,d\beta+\beta\wedge du+u(du\wedge df+df\wedge du)
=\mathcal A.
$$
纵向场 $\partial_r$ 仍横截图像，$\alpha(\partial_r)=u$，因而分割集在底面参数下仍为 $\Gamma$。在分割集上 $\beta_f=\beta$，而且 $\beta\wedge du=\mathcal A\ne0$；所以 $\beta_f$ 不会在那里消失，特征奇点仍避开分割线。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**解。** 由习题 15.5，图像的限制一形式是 $\beta_0+u\,df$；若它恰好等于 $\beta_1$，则 $df$ 是所求延伸。反过来，若延伸为某个 $df$，等式 $\beta_1=\beta_0+u\,df$ 在 $u\ne0$ 处成立。正则零集没有内点，连续性使等式在 $\Gamma$ 上也成立，故 $r=f(x)$ 可用。
当 $\beta_1=\beta_0+u\,dy$ 时，$d(dy)=0$，所以接触正性在式（15.2）中仍由原来的 $\mathcal A$ 给出：增量为 $u(du\wedge dy+dy\wedge du)=0$。但 $dy$ 沿 $y$ 圆周的周期积分是 $2\pi$，不可能等于某个全局函数的微分。因此指定的等式不能用投影恒等的图像实现，定理 16.1 允许的底面再参数化不是多余的。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**解。** 记 $u=\cos(kx)$、$v=\sin(kx)$。设 $Z=-v\partial_r+u\partial_y$，则 $Z\in\ker\alpha_\tau$，且
$$
d\alpha_\tau=k\,dx\wedge(-v\,dr+u\,dy),\qquad
\iota_Zd\alpha_\tau=-k\,dx .
$$
故 $V_\tau=(c/k)Z$ 满足（16.1），甚至在整个切空间上抵消 $\partial_\tau\alpha_\tau=c\,dx$。由 Cartan 公式得 $\Psi_\tau^*\alpha_\tau=\alpha_0$。积分速度（$x$ 不动）给
$$
\Psi_\tau(x,y,r)=\bigl(x,y+\tau c u/k,r-\tau c v/k\bigr),
\qquad i_1(x,y)=(x,y-c u/k,c v/k).
$$
在 $i_1$ 下，$dr$ 变为 $c u\,dx$，$dy$ 变为 $dy+c v\,dx$。于是 $i_1^*\alpha_0=v\,dy+c(u^2+v^2)\,dx=v\,dy+c\,dx=\beta_1$。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**解。** 各个单边界区域满足 $\chi(R_\pm)=1-2g_\pm$，故评价为 $2(g_--g_+)$。沿一个圆粘回时，被粘合处的 Euler 示性数为零，所以总示性数为 $2-2(g_++g_-)$，总属是 $g_++g_-$。
将 $Y$ 换成 $-Y$，$\alpha(Y)$ 反号，正、负两区互换；用反向的 $dr$ 后，为维持同一三维取向，底面取向也反向。接触平面的取向没有变化，因为 $\alpha$ 没变；所以基础类 $[\Sigma]$ 反号，Euler 评价跟着反号。这与（16.2）两项交换完全一致。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**解。** 增量 $\eta\,dz$ 是闭形式，且与 $du$ 成比例于同一个 $dz$，所以（15.2）的两个增量均为零。$u$ 未变，分割曲线不变。除两极外，$(z,\varphi)$ 是局部坐标，$\beta$ 的 $dz$ 系数非零，故没有奇点。两极处 $dz$ 限制在切平面上为零，$x\,dy-y\,dx$ 也为零。
令极点高度为 $z_*=\pm1$，写 $F(z)=\sin\Theta(z)/(1-z^2)$，则 $F(z_*)$ 有限且非零。用正交投影坐标 $(x,y)$，$dz$ 的一次项是 $-z_*(x\,dx+y\,dy)$。于是 $\beta$ 两系数的一阶矩阵是
$$
\begin{pmatrix}
-z_*\eta&-F(z_*)\\
F(z_*)&-z_*\eta
\end{pmatrix}.
$$
其行列式是 $\eta^2+F(z_*)^2>0$；再从 $\iota_X\sigma=\beta$ 求 $X$ 只乘以一个正行列式的线性变换，所以两极的切束指数都是 $+1$。提升到接触平面束时，南极 $u=1$ 保持该指数，北极 $u=(-1)^m$ 使指数乘以 $(-1)^m$。只数这两个零点，得到 $1+(-1)^m$。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**解。** 因 $R_+$ 是 $d$ 个圆盘，$\chi(R_+)=d$，共同边界是 $d$ 条圆。设 $R_-$ 的属为 $g_-$，它有 $d$ 条边界，故
$$
2-2g=\chi(\Sigma)=\chi(R_+)+\chi(R_-)=d+2-2g_--d.
$$
所以 $g_-=g$，而 Euler 评价为 $d-(2-2g-d)=2d+2g-2$。一般不论两区是否连通，共同边界皆为圆的并，其 Euler 示性数为零，所以
$$
\chi(R_+)-\chi(R_-)=\chi(\Sigma)-2\chi(R_-).
$$
闭定向曲面的每个分量具有偶数 Euler 示性数，右边仍为偶数。这个计算只用给定分割的拓扑，不把满足相同数字的分割自动当成任何固定接触结构里可实现的分割。

</div>

## 第十七章

<div data-mb-solution="ch17-sol01" data-mb-for="ch17-ex01">

**解。** $z'=3\sin^2t\cos t$，$x'=-\sin t$，故接触提升取 $y=-3\sin t\cos t$，这个式子在 $t=0,\pi$ 也光滑。除这两点外 $x'\ne0$ 已给空间正则性；两点处 $y'=-3$，故空间速度仍不为零。若两个不同参数有相同余弦，它们的正弦相反（按 $2\pi$ 取模）；此时正弦不能为零，所以 $\sin^3t$ 不同，前投影已是单射，空间提升便嵌入。在 $0$ 处 $x''=-1,y'=-3$，在 $\pi$ 处 $x''=1,y'=-3$；它们的二、三阶前投影行列式均非零。交叉扭数为 $0$、尖点数为 $2$、尖点符号一负一正，所以 $\operatorname{tb}=-1,\operatorname{rot}=0$。

</div>

<div data-mb-solution="ch17-sol02" data-mb-for="ch17-ex02">

**解。** 第一支的 $y$ 为 $2$、第二支为 $-1$，所以第一支始终是从 $+y$ 看见的近支。都沿增加的 $x$ 走时，两个 $x'$ 同号，式（17.1）给正交叉；反向走第二支时，符号变负，但几何斜率与 $y$ 均未改变。交换在题面中的名字只会给两支重新编号，不能改变按真实 $y$ 选出的近远次序，也不能改变速度乘积。

</div>

<div data-mb-solution="ch17-sol03" data-mb-for="ch17-ex03">

**解。** 整条结反向时，每个普通双点的两个横向速度同时乘 $-1$，故 $w(F)$ 不变。尖点的位置和个数没有动，所以 $c(F)$ 及 $\operatorname{tb}=w-c/2$ 都不变。取反向的局部参数后，$x''$ 的符号不变而 $y'$ 反号，同一个尖点的 $\kappa$ 变号。因此 $\operatorname{rot}$ 反号。这与让接触平面中的切向绕数倒着走一致。

</div>

<div data-mb-solution="ch17-sol04" data-mb-for="ch17-ex04">

**解。** 记原参数为 $u$、竖移副本的参数为 $v$。混合交叉要求 $u^2=v^2$ 和 $u^3=v^3+\varepsilon$。不可能 $v=u$，故 $v=-u$，而 $2u^3=\varepsilon$ 唯一给 $u=(\varepsilon/2)^{1/3}>0$。各自的 $y$ 为 $3u/2$ 和 $3v/2$，原支是近支。横向速度 $2u$、$2v$ 相反，交叉符号为负。直接在 $(x,z)$ 平面算近、远速度行列式是 $12u^3>0$；插入 $\partial_y$ 时多一个负号，给同一结果。

</div>

<div data-mb-solution="ch17-sol05" data-mb-for="ch17-ex05">

**解。** $w=3,c=6$，故 $\operatorname{tb}=3-3=0$。尖点符号之和是 $4-2=2$，所以 $\operatorname{rot}=1$。第十四章公式给 $\operatorname{sl}(T_+)=0-1=-1$。只数总数 $c$ 就能确定 $\operatorname{tb}$ 的尖点扣项 $-3$，却不能确定 $\operatorname{rot}$ 的尖点和；后者需要每个尖点沿曲线的过线方向。

</div>

## 第十八章

<div data-mb-solution="ch18-sol01" data-mb-for="ch18-ex01">

**解。** $s=-1$ 时是 $(x,z)=(2,2/5)$，$s=1$ 时是 $(-2,-2/5)$，两处 $y=1$，即共同切线斜率均为 $1$。在这两点 $x''=6s,y'=2s$，所以 $x''y'=12$。而
$$
\det(F'',F''')=2y'(x'')^2=144s
$$
在两个点分别为 $-144$ 与 $144$。行列式的符号刻画两、三阶前投影图形的相对定向，式（17.3）还包含 $x''$ 的符号；此处 $x''$ 与 $y'$ 同时变号，因此两个旋转符号都为 $-1$。

</div>

<div data-mb-solution="ch18-sol02" data-mb-for="ch18-ex02">

**解。** 由 $z'=s\cdot3(s^2-1)$ 得 $z(s)=\tfrac34 s^4-\tfrac32s^2$（省略加法常数）。若两个不同参数有同一个 $x$，如在正文则 $s^2+st+t^2=3$，且 $st<1$。对高度差，
$$
\frac{z(s)-z(t)}{s-t}=\tfrac34(s+t)(1-st).
$$
故高度相同当且仅当 $t=-s$，进一步 $s^2=3$。唯一双点的两支是 $s=\pm\sqrt3$，投影在 $(0,9/4)$，斜率 $y=s$ 不同；两处 $x'=6$ 均正，交叉符号为 $+1$。当 $s=\pm1$ 时 $x''=6s,y'=1$，尖点旋转符号异号，净贡献零。和原来的直弧相比，若按同样办法在两端截断并局部替换，扭数加 $1$ 会抵消两尖点的 $-1$，两个不变量的改变量都是 $0$。并不是所有加两个尖点的图都是稳定化。

</div>

<div data-mb-solution="ch18-sol03" data-mb-for="ch18-ex03">

**解。** 目标 $(-6,1)$ 由式（18.5）要求 $k_++k_-=5$、$k_+-k_-=1$，唯一解是 $k_+=3,k_-=2$，因此可由三次正、两次负稳定化得到。正横截推开的自链绕为 $\operatorname{tb}-\operatorname{rot}=-7$，也和从 $-1$ 减 $6$ 一致。目标 $(-5,1)$ 则要求总次数为 $4$、次数差为 $1$；总数和差必须同奇偶，故任何这类操作序列都不能得到它。这个结论只针对从所给起点稳定化的路线。

</div>

<div data-mb-solution="ch18-sol04" data-mb-for="ch18-ex04">

**解。** 在接触缩放下，$d(\epsilon^2 z)-(\epsilon y)\,d(\epsilon x)=\epsilon^2(dz-y\,dx)$。普通等比缩放只给 $\epsilon dz-\epsilon^2 y\,dx$，一般不是同一接触形式的非零倍数，例如 $\epsilon\ne1$ 时取接触切向 $X=\partial_x+y\partial_z$ 且 $y\ne0$，其上的取值不是零。接触缩放使三个坐标同时趋于零，故可把固定大小的局部模型装进任意小的盒内。它把 $x''$ 和 $y'$ 都乘正数 $\epsilon$，乘积符号不变；普通双点的判别也用不变号的 $x'$ 乘积。

</div>

<div data-mb-solution="ch18-sol05" data-mb-for="ch18-ex05">

**解。** 每一步的普通同位由 §18.2 给出，故所有结果都有原来的普通结型。做 $k$ 次负稳定化后，$\operatorname{tb}=\operatorname{tb}(\gamma)-k$、$\operatorname{rot}=\operatorname{rot}(\gamma)-k$。不同 $k$ 的 $\operatorname{tb}$ 不同，排除了 Legendrian 同位。两者之差恰保持为 $\operatorname{tb}(\gamma)-\operatorname{rot}(\gamma)$，就是这些正横截推开的自链绕数。自链绕相等是横截同位的必要条件，本题的这个不变量计算并没有证明它们横截同位。

</div>


## 第十九章

<div data-mb-solution="ch19-sol01" data-mb-for="ch19-ex01">

**解。** 令 $\theta_*=\arctan(4/3)\in(0,\pi/2)$。在 $\alpha_2$ 上 Reeb 方向的角度是 $4\pi z$，速度长度为一。要正向沿 $(3,4)$，需 $4\pi z=\theta_*\pmod{2\pi}$，故模一恰有两个高度
$$
z=\frac{\theta_*}{4\pi},\qquad z=\frac{\theta_*}{4\pi}+\frac12.
$$
原始对的长度为五，故最小正周期为五。对 $(-3,-4)$，所需方向角改为 $\theta_*+\pi$，两个高度分别往上加 $1/4$，周期仍为五。方向反了，闭轨道所在的层也换了。

</div>

<div data-mb-solution="ch19-sol02" data-mb-for="ch19-ex02">

**解。** 直接算 $D=(a\cos)(2\pi b\cos)-(-2\pi a\sin)(b\sin)=2\pi ab>0$，故为接触形式。令 $\vartheta=2\pi z$，则
$$
H_{p,q}=ap\cos\vartheta+bq\sin\vartheta.
$$
这个非零正弦函数在一周内恰有一处正极大和一处负极小；（19.3）挑出正极大，所以周期是 $\sqrt{(ap)^2+(bq)^2}$。原始整数对只描述绕行方向，每一坐标的权重由接触形式给出；权重不都是一时，不能用绕行向量自身的欧氏长度代替周期。

</div>

<div data-mb-solution="ch19-sol03" data-mb-for="ch19-ex03">

**解。** 两个高度都满足 $\rho'=0$，所以只剩式（19.2）的第一项。$z=0$ 时 $\rho=3,\theta=0$，得 $R=(1/3)\partial_x$，按 $(1,0)$ 绕行，周期三。$z=1/2$ 时 $\rho=1,\theta=\pi$，得 $R=-\partial_x$，按 $(-1,0)$ 绕行，周期一。虽然以无向斜率看都是平行于 $x$ 轴，它们的有向绕行和实际周期都不同。

</div>

<div data-mb-solution="ch19-sol04" data-mb-for="ch19-ex04">

**解。** 对 $\alpha_n$ 有 $D=2\pi n$，故接触体积密度是 $2\pi|n|\,|dx\,dy\,dz|$；坐标基本块体积为一，总接触体积为 $2\pi|n|$。乘常数 $c>0$ 后楔积变成 $c^2\alpha_n\wedge d\alpha_n$，体积乘 $c^2$。新 Reeb 场是 $R_n/c$，因它满足新的两条定义方程，故每条闭轨道的几何路径不变，但走一圈用时乘 $c$。

</div>

<div data-mb-solution="ch19-sol05" data-mb-for="ch19-ex05">

**解。** 每次往流动方向回到 $x=0$，需要时间 $1/|R_x|$，$y$ 按无理数 $\beta=R_y/|R_x|$ 作圆周平移。给任意整数 $M>1$，将 $0,\beta,\ldots,M\beta$ 的小数部分放入 $M$ 个长度 $1/M$ 的区间，鸽巢原理给某个正整数 $j$ 使 $j\beta$ 与整数差一个非零有符号数 $\delta$，且 $|\delta|<1/M$。从同一初相位按 $j$ 步为一组向前迭代，前 $\lfloor1/|\delta|\rfloor+1$ 个点沿正向或反向形成间隔不超过 $|\delta|$ 的网，故整个向前轨迹在截面圆中稠密。给任意目标 $x$，可从截面出发按流动方向经过一个固定时间达到这一坐标；这只给截面上的 $y$ 加同一个量。因此轨道在每个固定 $x$ 的圆上都可任意逼近每个 $y$，于是它在整个二维环面中稠密。

</div>

## 第二十章

<div data-mb-solution="ch20-sol01" data-mb-for="ch20-ex01">

**解。** 写分子 $V=\partial_x-F_z\partial_y+F_y\partial_z$。把它缩并到 $F_y\,dy\wedge dx+F_z\,dz\wedge dx+dz\wedge dy$：$dx$ 系数为 $F_y(-F_z)+F_zF_y=0$，$dy$ 系数为 $-F_y+F_y=0$，$dz$ 系数为 $-F_z-(-F_z)=0$。再算 $\alpha_\epsilon(V)=F-zF_z=D$，故除以 $D$ 获得 Reeb 场。另一方面，用截面时间 $x$ 沿轨道对 $F$ 求导，得到 $F_y(-F_z)+F_zF_y=0$，所以截面流的每条轨迹留在某一条 $F$ 的等值线上。

</div>

<div data-mb-solution="ch20-sol02" data-mb-for="ch20-ex02">

**解。** $\epsilon=0$ 时返回值为 $(y+\sigma z,z)$。由于 $|\sigma z|<1$，返回要求的整数只能是零，故全体闭轨道正好是每个 $y$ 对应的 $z=0$ 圈。在那一层 $D=1$，一周的 Reeb 周期为一。导数为 $\begin{pmatrix}1&\sigma\\0&1\end{pmatrix}$，特征值一的代数重数为二，其特征空间由 $\partial_y$ 张成，因为 $\sigma>0$。这既反映了整圈固定点的切方向，也表明尽管有剪切，每条闭轨道仍然退化。

</div>

<div data-mb-solution="ch20-sol03" data-mb-for="ch20-ex03">

**解。** 两个定点分别在 $y=0$、$y=1/2$。它们的周期是 $1+1/16=17/16$ 和 $1-1/16=15/16$。乘子中 $\sqrt{\sigma\epsilon}=1/4$，故第一条的乘子是 $\exp(\pm i\pi/2)=\pm i$，第二条是 $\exp(\pm \pi/2)$。前者的乘子在单位圆且不实，为椭圆型；后者为双曲型。因此周期较长的是椭圆型。

</div>

<div data-mb-solution="ch20-sol04" data-mb-for="ch20-ex04">

**解。** 若 $x$ 增加 $k$ 后返回，$y$ 提升的整数变化绝对值小于 $k\sigma d<1$，故变化为零；于是提升和其导数都是周期 $k$。记 $\bar y=k^{-1}\int_0^k y\,dx$，以与定理 20.2 相同的分部积分得到
$$
\int_0^k|y'|^2\le \sigma(2\pi)^2\epsilon \int_0^k|y-\bar y|^2 .
$$
周期 $k$ 的零均值 Poincaré 下界系数为 $(2\pi/k)^2$，所以 $k^2\sigma\epsilon<1$ 时 $y$ 必为常数。由（20.2）只能是 $z=0$ 和 $y=0$ 或 $1/2$。这些轨道本身在 $x$ 增加一时已闭合，故此处走过的是原轨道的 $k$ 次覆盖。

</div>

<div data-mb-solution="ch20-sol05" data-mb-for="ch20-ex05">

**解。** 此时 $D=1+\epsilon V+\sigma z^2/2>0$，截面系统为 $y'=\sigma z,\ z'=\epsilon V'(y)$。对一次回返，由 $\sigma d<1$ 可将 $y$ 作周期一的实提升。用 Lipschitz 界 $\epsilon\|V''\|_\infty$ 重做分部积分，
$$
\int_0^1 |y'|^2 \le \sigma\epsilon\|V''\|_\infty\int_0^1|y-\bar y|^2
<(2\pi)^2\int_0^1 |y-\bar y|^2
$$
若右端的均方不为零，就与 Poincaré 不等式矛盾。因此只有常值解，即 $z=0$、$V'(y)=0$，没有额外的一次回返轨道。每个这样的定点的 Reeb 周期为 $1+\epsilon V(y)$。在非退化临界点，截面向量场线性化的特征值平方为 $\sigma\epsilon V''(y)$；极小点给一正一负实特征值，时间一乘子正实互逆且非一，为双曲型。极大点给纯虚特征值 $\pm i\sqrt{-\sigma\epsilon V''(y)}$，其虚部模严格介于零和 $\pi$，所以时间一乘子非实且在单位圆，为椭圆型。退化临界点可能也给出轨道，但不属于这里的非退化计数。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**练习 21.1 解。** 两条基变化可取 $\Xi$ 为 $(Y,Z)=((0,1),(0,0))$，$\widetilde\Xi$ 为 $((0,0),(0,1))$。都满足 $g(v,Y)=g(v,Z)=0$。用 $d\alpha=\sum_i dp_i\wedge dq^i$，在这两个向量上的值是 $0-g((0,1),(0,1))=-1$，所以次序 $(a,b)$ 下形式确为 $db\wedge da$。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**练习 21.2 解。** 沿测地线 $T$ 平行，且 $R(\mathcal Y,T)T$ 与 $T$ 正交，故 $u(t)=g(\mathcal Y,T)$ 满足 $u''=0$。单位速条件在 $s$ 上求导给 $0=g(\nabla_s\partial_t\gamma_s,T)=g(\nabla_t\mathcal Y,T)=u'$。因此 $u$ 是常数。将原测地线换成 $\gamma(t+su)$ 的变分场恰为 $uT$，所以这一分量就是沿轨道的时间平移；接触平面要求 $u(0)=0$，恰去掉它。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**练习 21.3 解。** 曲率为零，法方程给 $y(L)=a+Lb,y'(L)=b$，故 $M_\gamma=\begin{pmatrix}1&L\\0&1\end{pmatrix}$。乘子一出现，轨道退化。但有零起值的法解只能写成 $y(t)=bt$，在另一正时刻也为零便强制 $b=0$。切向 Jacobi 分量为仿射函数，若两端也为零就恒零。因此没有任意正长度的共轭端点。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**练习 21.4 解。** 走 $k$ 圈的矩阵是 $M_\gamma^k$，因为每圈回到同一点与同一接触标架。乘子为 $e^{\pm ik\theta}$，所以退化当且仅当 $k\theta\in 2\pi\mathbb Z$。若 $\theta/(2\pi)$ 无理则任何正整数遍历都不退化；若它为既约比 $r/s$，第一次退化在 $k=s$。实双曲情形的乘子为 $\lambda^k,\lambda^{-k}$，绝对值分别大于一、小于一，所以无论原来的实根正负都不退化。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**练习 21.5 解。** 周期性使 $\Phi(t+L)$ 与 $\Phi(t)\Phi(L)$ 都解同一矩阵方程 $Z'=\begin{pmatrix}0&1\\-\kappa(t)&0\end{pmatrix}Z$，且在 $t=0$ 同值 $\Phi(L)$，故二者相等。由 $t_0$ 到 $t_0+L$ 的传播是 $\Phi(t_0+L)\Phi(t_0)^{-1}$；代入即得 $\Phi(t_0)\Phi(L)\Phi(t_0)^{-1}$。它与原一圈矩阵相似，故迹和特征值均相等。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**练习 22.1 解。** 在（22.1）中 $k=2$，两乘子为 $e^{2L},e^{-2L}$。可从解 $y=e^{2t}$ 和 $y=e^{-2t}$ 直接读特征方向 $(1,2),(1,-2)$，其斜率比分别为常数 $2,-2$。伸长方向积分为 $\int_0^L2\,dt=2L=\log(e^{2L})$。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**练习 22.2 解。** 写 $f(r)=\cos(kr)$。Christoffel 符号中的 $\Gamma^r_{ss}=-ff'$、$\Gamma^s_{rs}=f'/f$ 由度量直接求出。因 $f'(0)=0$、$f(0)=1$，$(0,s=t)$ 是单位速测地线，走 $L$ 闭合。用上述符号算 $R(\partial_r,\partial_s)\partial_s=-ff''\partial_r$，具体为 $\nabla_r(-ff'\partial_r)-\nabla_s((f'/f)\partial_s)$，两项中的 $(f')^2$ 消去。因此高斯曲率为 $-f''/f=k^2$。$kL=\pi$ 给 $\Phi(L)=-\mathrm{Id}$，没有乘子一，所以一圈非退化；然而 $y(t)=\sin(kt)$ 在两端为零，端点共轭。第二圈才有 $(-\mathrm{Id})^2=\mathrm{Id}$ 的周期退化。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**练习 22.3 解。** 最后一段的矩阵在左边，令 $C=\cosh(ks),S=\sinh(ks)$，总矩阵为
$$
\begin{pmatrix}1&t\\0&1\end{pmatrix}
\begin{pmatrix}C&S/k\\kS&C\end{pmatrix}
=\begin{pmatrix}C+tkS&S/k+tC\\kS&C\end{pmatrix}.
$$
总迹为 $2C+tkS>2$，而两因子行列式都为一，所以总矩阵行列式一、大根大于一且小根正而小于一。实际的平坦一段没有单独产生双曲性，却不会把已有的双曲性抵消。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**练习 22.4 解。** 把 $z'=A-z^2$ 在一圈积分，因 $z(L)=z(0)$ 得 $\int_0^L z^2=\int_0^L A$。再用 Cauchy–Schwarz，
$$
\frac{\log\mu}{L}=\frac1L\int_0^L z
\le\sqrt{\frac1L\int_0^L z^2}
=\sqrt{\frac1L\int_0^L A}.
$$
由于 $z>0$，等号恰在 $z$ 恒常，而方程此时要求 $A=z^2$ 恒常。反过来，当 $A>0$ 恒常，伸长方向是指数解，斜率比恒定，确取等。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**练习 22.5 解。** 对反向系数 $A(-t)$ 用伸长构造，得到 $w>0$ 且 $w(t+L)=\nu w(t)$、$a\le w'/w\le b$，其中 $\nu>1$。令 $y(t)=w(-t)$，则 $y''(t)=A(t)y(t)$、$y>0$，且 $y'/y=-w'(-t)/w(-t)$ 位于 $[-b,-a]$。一圈有 $y(t+L)=\nu^{-1}y(t)$，导数也同乘这个数，因此这是原矩阵的小乘子。行列式一及原大乘子 $\mu$ 说明 $\nu^{-1}=\mu^{-1}$。

</div>

## 第二十三章

[返回第二十三章](23_heisenberg_horizontal_curves_and_vertical_distance.md#习题)

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**解。** 记 $A=(a,0,0)$、$B=(0,b,0)$。先乘 $AB=(a,b,ab/2)$，再乘 $A^{-1}=(-a,0,0)$，横坐标归零，高度再增加 $ab/2$，得 $(0,b,ab)$；最后乘 $B^{-1}$ 得 $(0,0,ab)$。这四次左平移的对应水平路径在平面沿四条边绕矩形一圈，有向面积为 $ab$；平面位移抵消而高度不抵消。交换绕行的顺序会改面积符号。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**解。** 不论高度怎样，水平长度都等于投影曲线的长度，因此至少是平面两点间的直线距离 $|q|$。沿直线 $p(t)=tq$ 时 $p\wedge\dot p=0$，高度始终零，这个下界达到。当 $q\ne0$，若 $\int|\dot p|=|\int\dot p|$，由积分三角不等式的取等条件，$\dot p$ 必几乎处处是 $q$ 的非负倍数；故投影沿固定线段不回头。参数速度可改，几何路径不另有弯曲解。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**解。** 正方形边长 $\sqrt z$，一圈周长 $4\sqrt z$，升高确为 $z$。单圈圆最短长 $\sqrt{4\pi z}=2\sqrt{\pi z}$，所以正方形与最短路的长度比是 $2/\sqrt\pi>1$。两种候选达成同一有向面积，但角并不能节约水平长度。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**解。** 先用起点的逆元 $(-1,0,0)$ 左平移终点，得
$$
(-1,0,0)\cdot(1,1,1/2)=(0,1,0)
$$
因为群乘的额外高度恰为 $-1/2$。所以距离等于从原点沿 $y$ 轴走一段单位长度，即一。若只取三维坐标差，则误把这个本来是水平直走的路径当成还需额外升高的路径。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**解。** 伸缩 $\delta_\lambda$ 把单位距离球送到半径 $\lambda$ 的球，其坐标 Jacobian 为 $\lambda\cdot\lambda\cdot\lambda^2=\lambda^4$，所以 $|B_\lambda|=\lambda^4|B_1|$。由 (23.3) 及平面位移下界，单位球落在 $|q|<1,\ |z|<1/4$ 的有限体积区域中；由上界 $|q|+\sqrt{4\pi|z|}$，它又包含 $|q|<1/3,\ |z|<1/(36\pi)$ 的正体积区域。故系数有限且严格为正。

</div>

## 第二十四章

[返回第二十四章](24_heisenberg_geodesic_dido_and_cut_locus.md#习题)

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**解。** 在 (24.3)，$F(\pi)=\pi/[4(1-\cos\pi)]=\pi/8$，由单调性转角只能为 $\pi$。弧长是 $r\pi/2$，即半径 $r/2$ 的半圆周长。返回直弦时面积积分为零（直弦延长线过原点），所以开弧本身给出的面积恰为半圆面积 $\tfrac12\pi(r/2)^2=\pi r^2/8$，与高度一致。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**解。** 写 $s=z/r^2$。由 $F(\theta)=\theta/12+O(\theta^3)$ 反解 $\theta=12s+O(s^3)$。弧长因子有 $\theta/(2\sin(\theta/2))=1+\theta^2/24+O(\theta^4)$，在零附近是偶函数。因此
$$
d_{\rm CC}=r+\frac{6z^2}{r^3}+O\left(\frac{z^4}{r^7}\right).
$$
高度改号只会反转转角，长度不变，故没有带符号的一次修正。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**解。** 左乘 $(p,w)^{-1}=(-p,-w)$ 后，终点为 $(q-p,z-w-\tfrac12p\wedge q)$。在题给两点中 $p\wedge q=1$，新平面位移为 $(-1,1)$、新高度为 $-1/2$。因 $r>0$ 且 (24.3) 的 $F$ 为严格递增的奇函数，最短弧的转角为负。直接看原高度差是零，反而会错误地选一条直线。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**解。** 令 $\theta=2\pi$，由 (24.2) 得 $r=0$ 且 $z=v^2/(4\pi)$，所以 $v=\sqrt{4\pi z}$，在时间区间长度为一时速度就是全程长度，恰等于 (23.4)。初速度的单位方向可取任意圆周角；除去同一角的整圈重写，每个方向给一条不同的基于原点、逆时针的平面圆和相应的水平提升。因此有一个圆周族的最短路径，不只两条。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**解。** 反射使 $\alpha$ 整体变成 $-\alpha$，所以允许的水平切方向不变，只是投影图形被反射，欧氏长度仍相同。$x\,dy-y\,dx$ 变负，故面积与高度变号；平面反射也使角速度相对原定向变号，转角变成 $-\theta$。代 (24.3) 左右边都取负，而长度公式只含绝对值。因此在固定平面半径下 $z$ 和 $-z$ 有同样距离；若还要固定平面端点的方向，可在反射后旋转回来，旋转不改高度或长度。

</div>

## 第二十五章

[返回第二十五章](25_heisenberg_exponential_jacobian_and_ball_volume.md#习题)

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**解。** 由指数与正弦的展开，复作用 $A=1+\mathrm i\theta/2+O(\theta^2)$，而 $C=\theta/12+O(\theta^3)$。在 $\theta=0$，当 $v$ 变化时水平导数是恒等、竖直导数为零；当 $\theta$ 变化时两份导数分别为平面的 $\mathrm iv/2$ 与高度的 $|v|^2/12$。这是块上三角的导数矩阵，行列式为 $|v|^2/12$，恰是 $J(0)=1/12$ 所给的结果。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**解。** 此处 $A(2\pi)=0,A'(2\pi)=1/(2\pi)$，而 $C(2\pi)=1/(4\pi),C'(2\pi)=-1/(4\pi^2)$。因此
$$
D\operatorname{Exp}(\delta v,0)
=\bigl(0,\langle v,\delta v\rangle/(2\pi)\bigr),\qquad
D\operatorname{Exp}(0,\delta\theta)
=\left(v\,\delta\theta/(2\pi),-\frac{|v|^2}{4\pi^2}\delta\theta\right).
$$
总核由 $\delta\theta=0,\ \delta v\perp v$ 给出，正是只旋转初速度而不变速度大小的方向。竖轴上同一个终点的所有同向单圈最短路就是这样成族出现的。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**解。** 去掉零测度竖轴，参数联合密度相对于 $d\rho\,d\beta\,d\theta$ 正比于 $\rho^3J(\theta)$，且三变量范围分别为 $(0,1)$、一个整圆与 $(-2\pi,2\pi)$，没有相互限制。因此归一化常数逐项分解，$\rho$ 与 $\theta$ 独立，且
$$
\mathbb P(\rho\le a)=\frac{\int_0^a\rho^3\,d\rho}{\int_0^1\rho^3\,d\rho}=a^4.
$$
方位角也独立且均匀；该结论是指球内体积采样，而不是在参数盘内随便均匀抽一个初速度再将它推到球内。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**解。** 由 $\cos\pi=-1,\sin\pi=0$，有 $J(\pi)=4/\pi^4$。写 $N(t)=2(1-\cos t)-t\sin t$，在 $2\pi$ 有 $N=0,\ N'=-2\pi$。所以
$$
J(t)=\frac{2\pi-t}{(2\pi)^3}+O\bigl((2\pi-t)^2\bigr)
\qquad(t\uparrow2\pi).
$$
这是简单零点；乘上非零速度平方后，端点映射行列式也按一阶趋零。行列式的零点阶与导数的核维数概念不同，本例两者恰都为一。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**解。** 距离伸缩使半径 $a\le R$ 的球的体积占比为 $(a/R)^4$，常数自动相消。因此距离的密度在 $(0,R)$ 为 $4a^3/R^4$；均值和二阶矩分别为
$$
\int_0^R a\frac{4a^3}{R^4}\,da=\frac{4R}{5},\qquad
\int_0^R a^2\frac{4a^3}{R^4}\,da=\frac{2R^2}{3}.
$$
只使用齐次体积指数便可得这两个统计量，不必知道单位球横竖的精确轮廓。

</div>

## 第二十六章

[返回第二十六章](26_heisenberg_distance_eikonal_and_ball_profile.md#习题)

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**解。** $z=0$ 时 $\theta=0,D=r$，所以 $D_r=1,D_z=0$。由 $F'(0)=1/12$，固定 $r$ 有 $\partial_z\theta=12/r^2$，代 $D_z=\theta/D$ 得 $D_{zz}=12/r^3$。第二十四章已经算得 $D=r+6z^2/r^3+O(z^4/r^7)$，它的二阶系数给同样的读数。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**解。** 此时 $D=\pi r/2$，故 $D_r=0,D_z=2/r$。水平导数向量为 $\nabla_qD+(D_z/2)J_{\!p}q=J_{\!p}q/r$，恰为切向的单位向量。它没有平面径向分量，但是沿着接触平面中的两条允许方向移动时，高度也跟随变化，竖直导数由此参与水平程函式。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**解。** 最高圈上可取 $(2/\pi,0,1/(2\pi))$ 和 $(-2/\pi,0,1/(2\pi))$。两点各自距离一，而中点是 $(0,0,1/(2\pi))$，由垂直距离式得到 $\sqrt{4\pi/(2\pi)}=\sqrt2>1$。所以连接这两点的欧氏线段不全在闭距离球内。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**解。** 令 $\eta=2\pi-\theta$。有 $r=R\eta/(2\pi)+O(\eta^2)$，而 $z_+(r)=R^2/(4\pi)+R^2\eta/(4\pi^2)+O(\eta^2)$，故右斜率为 $R/(2\pi)$。沿上边界 $D=R$，偏轴处隐式求导给 $z_+'(r)=-D_r/D_z=-R\cos(\theta/2)/\theta$，趋轴时 $\theta\to2\pi$，又得 $R/(2\pi)$。斜率为正，和欧氏球的凸圆顶轮廓不同。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**解。** 在 $0<\theta<2\pi$，终点平面方向是初速度方向加 $\theta/2$，末端速度则是初方向加 $\theta$。所以 $(XD,YD)$ 是角 $\varphi+\theta/2$ 的平面单位向量。从固定 $z>0$ 处向轴趋近时 $\theta\to2\pi$，该单位向量趋向 $-(\cos\varphi,\sin\varphi)$，随进入方位改变。其在进入的径向方向上的投影恒趋于 $-1$，正好是 (26.4) 的右方向导数；不同方位的极限不拼成一个线性微分。

</div>

## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

在权重为二的平面，物理面积只须为 $\pi/4$，故单圈半径为 $1/2$、周长为 $\pi$。在权重为一的平面则要面积 $\pi/2$，半径为 $1/\sqrt2$、周长为 $\sqrt2\,\pi$。每一张单用的最优圆都由引理 27.1 的等号保证，不能另用更短形状完成相同面积。在可同时用两张平面的模型中，(27.5) 给 $D^2=4\pi(\pi/2)/2=\pi^2$，由第一张平面单独达到。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

所有最快平面以正向 $2\pi$ 转角走一圈，第三平面静止。定理 27.1 要求 $|v_1|^2+|v_2|^2=4\pi(3\pi)/3=4\pi^2$。于是第一组可取 $v_1=(2\pi,0)$、$v_2=v_3=0$。第二组可取 $v_1=v_2=(\sqrt2\,\pi,0)$、$v_3=0$。后一组在每张平面贡献 $3(2\pi^2)/(4\pi)=3\pi/2$ 的高度；两者合成长度都是 $2\pi$，虽分别出现一圈和两圈，二维投影的周长不应直接相加。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

单位半径的单圈用单位时间参数化，故 $E_0=(2\pi)^2/2=2\pi^2$、$A_0=\pi$。放在第一平面时 $E_0-\lambda\beta_1A_0=2\pi^2-\pi\cdot2\pi=0$，放在第二平面时为 $2\pi^2-\pi\cdot\pi=\pi^2$。若第一圈反向，能量不变，$A_0$ 变成 $-\pi$，二次贡献变为 $4\pi^2$。因此临界零代价只发生在权重最大的平面，且须同时满足方向的要求。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

反射每张平面改变有向面积的符号，却不改变速度模长；令竖坐标也反号后，约束两侧都乘 $-1$，所以这是等距变换。将 $q$ 乘 $c$，速度乘 $c$，右侧每项是位置与速度的乘积，因而乘 $c^2$。配合将 $z$ 乘 $c^2$，可行路径一一对应，长度乘 $c$（逆变换用比例 $1/c$），故距离也乘 $c$。若把权重都乘 $b$，配合 $z\mapsto bz$、保持 $q$ 和速度不动即可；特别地 $D_{b\beta}(q,bz)=D_\beta(q,z)$。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

同高度使 $A(p+w)-A(p)=0$，所以能量差就是 (27.4) 左端。第一平面的系数 $1-|\lambda|\beta_1/(2\pi)=1-1/2=1/2$，第二平面的系数 $1-|\lambda|\beta_2/(2\pi)=1-1/6=5/6$。保持各平面的单独下界，可得 $\tfrac12E_0(w_1)+\tfrac56E_0(w_2)$，这不小于 $E(w)/2$。只动第二平面时直接由该项得到 $5E(w)/6$ 的下界；这是一条对所有给定同高度扰动都成立的估计，不宣称每个固定 $p$ 都有扰动能取等。

</div>

## 第二十八章

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

$\Lambda=2\pi/2=\pi$，而慢平面的临界转角是 $\pi$。因此 $Z_*=r^2F(\pi)=\pi r^2/8$，边界在 $z=\pm\pi r^2/8$。当 $|z|>Z_*$ 时，慢平面速度平方固定为 $r^2/s(\pi)^2=\pi^2r^2/4$；最快平面的是 $2\pi(|z|-\pi r^2/8)$。两者相加给 $D^2=2\pi|z|$，所以距离是 $\sqrt{2\pi|z|}$。最快平面初速度方向任意而模长正且固定，解族是一维圆；在两条边界上这个圆收缩到一点，尽管 $r>0$ 时仍是偏轴割点。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

快平面端点非零，需解 $z=3\cdot 4 F(3\lambda)$。$F(\pi)=\pi/8$ 给右端 $12\pi/8=3\pi/2$，故由单调性 $\lambda=\pi/3$，两个平面的方程转角分别为 $\pi$ 与 $\pi/3$。第二个坐标端点为零且 $s(\pi/3)>0$，故实际速度为零，不描出一段圆。第一平面要求 $|v_1|=2/s(\pi)=\pi$，所以距离为 $\pi$。此时 $\lambda<2\pi/3$，是严格比较区间，任何在第二平面添加的非零圈都不能仍是同端点同高度的最短解。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

首次割时 $T=2\pi/(2|\lambda_0|)=\pi$。改成单位时间，慢平面初速度模长为 $\pi a$，转角为 $\pi$，所以弦长为 $s(\pi)\pi a=2a$，高度为 $C(\pi)(\pi a)^2=\pi a^2/2$。第一平面不动，因而条件恰是 $z=Z_*=\pi(2a)^2/8$，不是高于阈值。定理 28.1 说在此处只有一个恒速最短解；推论 28.1 又说延长后失去最短性。决定停止的是最快平面允许的比较阈值，即使当前路在该平面速度恰好为零也一样。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

全等时 $M$ 包含全部平面，$Z_*=S_*=0$，最快平面全为零等价于 $q=0$。由推论 28.1，割点是 $q=0,z\ne0$。若 $q\ne0$，(28.3) 的高度方程是 $z/(B\|q\|^2)=F(\lambda B)$，且 $D=\|q\|/s(\lambda B)$，与同一个半角函数控制的一平面情形一致。对竖直非零端点，所有 $2n$ 个实水平初速度坐标组成模长固定且非零的一组，解族为 $S^{2n-1}$。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

由于 $z>0$，解有 $\lambda>0$。固定 $\lambda$ 时，较小的 $\varepsilon$ 会减少 $2\varepsilon^2 F(2\lambda)$；单调反解故随 $\varepsilon$ 减小而令 $\lambda$ 增大。若极限小于 $\pi$，快平面的高度趋零，慢平面最多给 $Z_*=\pi r^2/8<z$，矛盾。令 $\delta=\pi-\lambda\to0^+$，由 (28.1) 得 $F(2\lambda)\sim \pi/(4\delta^2)$；慢平面的高度趋于 $Z_*$，所以
$$
2\varepsilon^2F(2\lambda)\longrightarrow z-Z_*,
\qquad
\frac{\delta}{\varepsilon}\longrightarrow
\sqrt{\frac{\pi}{2(z-Z_*)}}.
$$
又 $s(2\lambda)\sim \delta/\pi$，$e^{-\mathrm i\lambda}\to-1$，反解 $v_1=\varepsilon e^{-\mathrm i\lambda}/s(2\lambda)$ 即趋于 $-\sqrt{2\pi(z-Z_*)}$。把短弦乘 $e^{\mathrm i\varphi}$ 不改变方程中的弦长及乘子，只使这个极限初速度同乘 $e^{\mathrm i\varphi}$，所以各方位等价地选出了临界解族的不同成员。

</div>

## 第二十九章

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

由 $A_j(\lambda)=1+\mathrm i\beta_j\lambda/2+O(\lambda^2)$，$C(\theta)=\theta/12+O(\theta^3)$，在 $\lambda=0$ 处有
$$
\delta q_j=\delta v_j+\tfrac12\beta_j Jv_j\,\delta\lambda,\qquad
\delta z=\left(\sum_j\beta_j^2|v_j|^2/12\right)\delta\lambda .
$$
高度在固定乘子零处不依赖初速，故偏导对速度没有分量。这是块上三角矩阵，水平恒等块的行列式为一。因此给定两平面的值为 $(9\cdot4+1)/12=37/12$，与高度的具体初速度方向无关。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

这里 $m=1,n=2$，临界角是正向一圈。有 $v_1=(1,0)$ 时，按定理 29.1 余秩为一，秩是四；核要求乘子及慢速度变化都为零，$\delta v_1$ 垂直于 $(1,0)$，故形如 $(0,c)$。改成 $v_1=0,v_2\ne0$ 后，临界余秩变成二、秩为三；$\delta v_1$ 可以是任意二维向量，其他输入微分仍须零。这直接区分了球面微分核与半径为零的速度块退化。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

$n=3,m=2$，最快速度块是实四维向量，慢平面贡献两个实方向。最快速度非零时，乘子还贡献一个快弦方向，沿最快速度的改变贡献一个高度方向，故秩为 $2+1+1=4$，定义域维数七，余秩三。等高度、保持慢速度固定的最短路族是具有固定正半径的 $S^3$。在最快速度向量 $v_M$ 处，切空间由 $\langle v_M,\delta v_M\rangle=0$ 给出，正好是定理 29.1 算出的核。维数相符并非巧合：沿该族转动的参数处处映到同一个端点。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

所有转角都是 $\theta=B\lambda$，故乘积共给 $s(\theta)^{2n}$，求和给 $B^2s(\theta)^2F'(\theta)\|v\|^2$。合在一起是 $B^2s(\theta)^{2n+2}F'(\theta)\|v\|^2$。当 $\Lambda=2\pi/B$、$\delta=\Lambda-\lambda$ 时，$s(\theta)\sim\delta/\Lambda$，所以由 $F'(\theta)\sim 2\pi/(B^3\delta^3)$ 得
$$
\det D\operatorname{Exp}\sim
\frac{\|v\|^2}{\Lambda^{2n+1}}\,\delta^{2n-1}.
$$
这里没有任何慢平面，非零 $v$ 必使首个系数为正；当 $n=1$ 时退回一阶零点。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

$\Lambda=\pi$，慢转角在临界处为 $\pi$，$s(\pi)=2/\pi$，由 $F'(\theta)$ 的求导式得 $F'(\pi)=1/4$。所以 $P_L=4/\pi^2$，当 $v_1=0$ 时，括号内慢项的极限为 $(4/\pi^2)(1/4)a^2=a^2/\pi^2$，由 (29.4) 得
$$
\det D\operatorname{Exp}\sim \frac{4a^2}{\pi^6}\delta^2.
$$
若 $|v_1|=b>0$ 固定，最快项改为领先项，(29.4) 第一行给
$\det D\operatorname{Exp}\sim (4b^2/\pi^5)\delta$。即使慢速度仍非零，它产生的二阶项也不能改变这里的一阶读数。

</div>

## 第三十章

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

四维普通球体积为 $\omega_4R^4=\pi^2R^4/2$（例如按两张圆盘的相对半径积分可得）。其单位球面的面积为 $4\omega_4=2\pi^2$。把两平面互换时不改普通球的体积测度，所以每个二维速度块在径向平方的积分中恰占一半。故
$$
\int_{\|v\|<R}|v_1|^2dv
=\tfrac12\,2\pi^2\int_0^R \rho^5\,d\rho
=\frac{\pi^2R^6}{6}
=\frac{\omega_4 R^6}{3}.
$$
这就是 (30.1) 在 $n=2$ 时的 $n+1=3$ 分母。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

全等权重使被积函数为 $n B^2s(\theta)^{2n+2}F'(\theta)$；这里与单个速度项不同，求过速度块积分后须将 $n$ 项都加上。用 $d\lambda=d\theta/B$ 得
$$
|B_R|=\frac{n\omega_{2n}B R^{2n+2}}{n+1}
\int_{-2\pi}^{2\pi}s(\theta)^{2n+2}F'(\theta)\,d\theta .
$$
在 $n=1$ 时，该积分的偶性和 $\omega_2=\pi$ 给 $B\pi R^4\int_0^{2\pi}s^4F'\,d\theta$。用 (25.3) 算过的三维系数即为 $B R^4[1/12+(\pi/6)\operatorname{Si}(2\pi)]$；若 $B=1$ 正是原坐标常数，其余情况只把竖坐标伸长。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

由右侧估计，取 $|q|<R/2$ 与 $|z|<\beta_*R^2/(16\pi)$，其距离小于 $R/2+R/2=R$。由左侧估计，球内必有 $|q|<R$ 与 $|z|<\beta_*R^2/2$。两个直积的 Lebesgue 体积分别是水平普通球体积乘高度区间长度，故
$$
\frac{\omega_{2n}\beta_*}{2^{2n}\,8\pi}R^{2n+2}
\leq |B_R|
\leq \omega_{2n}\beta_*R^{2n+2}.
$$
上下界都显式保留最大权重，并不要求知道慢权重的具体比例；要算精确常数则仍须 (30.1)。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

$n=2$ 给 $Q_{\!H}=6$，故密度为 $6r^5/R^6$（$0<r<R$）。于是
$$
\mathbb E[\rho]=\frac67R,\qquad
\mathbb E[\rho^2]=\frac68R^2=\frac34R^2 .
$$
用同一分布，$\mathbb P(\rho>0.9R)=1-(9/10)^6=0.468559$。在半径相同的 Euclidean 球里指数应由普通维数给出；这里必须使用 CC 体积的六次方。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

把 $v=\rho\xi$ 代入 (29.2)，行列式正好带一个 $\rho^2$，其他因子为
$$
G(\xi,\lambda)=
\left(\prod_j s(\theta_j)^2\right)
\sum_j\beta_j^2s(\theta_j)^2F'(\theta_j)|\xi_j|^2 .
$$
普通速度极坐标的体积元还有 $\rho^{2n-1}$，故球内的参数分布密度与 $\rho^{2n+1}G(\xi,\lambda)$ 成比例。径向区间 $(0,R)$ 与其他变量的范围是直积，归一化后密度分解成两个因子的乘积，得到所求独立性。对于 $\beta=(2,1)$，在 $\lambda=0$ 的连续切片上，$G=(4|\xi_1|^2+|\xi_2|^2)/12$。它在单位球面上一张平面占满时等于 $1/3$，另一张占满时只等于 $1/12$，且邻近方向也连续不同，故该切片不是球面均匀分布。径向独立没有强制角向等权。

</div>

## 第三十一章

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

时间末端的坐标 $(x,2\pi)$ 被识别至 $(\varphi(x),0)$。起始处页内形式是 $\beta$，转回末端坐标对切向的拉回就是 $\varphi^*\beta$，正合 (31.2)。接缝的时间坐标只相差一个常数，故 $dt$ 一致；两端的小时间邻域中 $\beta_t$ 都恒定，所有高阶时间导数也匹配。因为 $\varphi$ 保页定向，$d_\Sigma(\varphi^*\beta)=\varphi^*d_\Sigma\beta$ 与 $d_\Sigma\beta$ 均为正面积形式。在定向二维切平面上，将两者写成同一个正面积元的正倍数；任意 $[0,1]$ 内凸系数给出的新倍数仍严格正。两倍数无需相等，也就是说不要求 $\varphi^*d_\Sigma\beta=d_\Sigma\beta$。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

有 $d_\Sigma\beta_t=dx\wedge dy$、$\dot\beta_t=\epsilon\chi'(t)dy$。对 $Y_t=a\partial_x+b\partial_y$，收缩是 $a\,dy-b\,dx$，故 $Y_t=-\epsilon\chi'(t)\partial_x$。它在 $\beta_t$ 下取零值，所以
$$
R_N=K^{-1}(\partial_t-\epsilon\chi'(t)\partial_x).
$$
也可直接验证 $d\alpha_N=(dx+\epsilon\chi'(t)dt)\wedge dy$，上式的向量处于其核中且 $\alpha_N$ 读数为一。按页角而不是实际时间参数化，有 $dx/dt=-\epsilon\chi'(t)$，所以 $x(t)=x(0)-\epsilon(\chi(t)-\chi(0))$。出现漂移是因为全空间微分含有 $dt\wedge\dot\beta_t$，不是页的面积发生改变。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

$f'=-4r,\ g'=10r$，故 $fg'-gf'=30r$，接触体积在 $r>0$ 为 $30r\,dt\wedge d\vartheta\wedge dr$。直角坐标中 $\alpha_B=(3-2r^2)d\vartheta+5(x\,dy-y\,dx)$，所以在书脊处 $\alpha_B\wedge d\alpha_B=30\,d\vartheta\wedge dx\wedge dy$，非零。式 (31.7) 在穿孔邻域给 $R_B=\frac13\partial_\vartheta+\frac{2}{15}\partial_t$。系数中的 $g'/D$ 与 $-f'/D$ 各有有限常数极限，且 $\partial_t=-y\partial_x+x\partial_y$ 作为向量场光滑并在中心为零。因此 $R_B$ 光滑延拓，书脊上为 $\frac13\partial_\vartheta$；这不等于说极坐标一形式 $dt$ 也光滑。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

在书脊附近写 $w=re^{it},z=\sqrt{1-r^2}e^{i\vartheta}$，于是 $f=1-r^2,g=r^2$。当 $r>0$ 时接触系数 $fg'-gf'=2r$；直角延拓在书脊的体积是 $2d\vartheta\wedge d(\operatorname{Re}w)\wedge d(\operatorname{Im}w)$。书脊沿 $\vartheta$ 正向，$\alpha$ 在该圆上等于 $d\vartheta$。在 $w\ne0$ 的全页上令 $z=x+iy$ 为圆盘坐标、$t=\arg w$，则 $\alpha=x\,dy-y\,dx+(1-x^2-y^2)dt$，其页内外微分是 $2dx\wedge dy$。直接展开还得 $\alpha\wedge d\alpha=2dt\wedge dx\wedge dy$，所以在 $z=0$ 那里也接触。近书脊由 (31.7) 给 $R=\partial_\vartheta+\partial_t$，其延拓在书脊上为 $\partial_\vartheta$，故该轨道最小正周期是 $2\pi$。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

固定 $\vartheta$，在圆盘半径 $r$ 的一圈上，$f(r)d\vartheta$ 的积分为零，$Kdt$ 的积分恒为 $2\pi K$。若有光滑延拓，其相对于局部直角坐标中固定平滑度量的范数在小闭邻域内有统一上界 $C$；半径 $r$ 的圆周长是 $O(r)$，故一形式的积分绝对值至多 $O(Cr)\to0$，矛盾。平方半径因子正是使圆周周期趋零的修改，且 $r^2dt=x\,dy-y\,dx$ 连同其导数真的光滑。

</div>

## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

先写 $R=a\partial_r+u\partial_\vartheta+v\partial_t$。收缩 $d\alpha_B=f'dr\wedge d\vartheta+g'dr\wedge dt$ 得 $a f'd\vartheta+a g'dt-(f'u+g'v)dr$。因 $f'<0$，其为零先给 $a=0$，再给 $f'u+g'v=0$。联立 $fu+gv=1$，解得 $u=g'/D,\ v=-f'/D$。因此翻过一页角周期 $2\pi$ 需要实际时间 $2\pi/v=2\pi D/(-f')$，期间 $\vartheta$ 改变 $u(2\pi/v)=2\pi g'/(-f')$。除非 $v=1$，这段时间不是页角的增量本身。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

比例 $B/A=3/2$，故实际角增量为 $3\pi$、取模后为 $\pi$，首次回页时间为 $2\pi\cdot4\cdot(3/2)=12\pi$。半径不为零时，必须经过两次返回才同时使页角和 $\vartheta$ 恢复，故最小正周期 $24\pi$；这期间沿书脊角方向共绕三圈。书脊自身的周期是 $2\pi f_0=8\pi$，所以上述周期是它的三倍，而首次回页时间是它的 $3/2$ 倍。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

$\varphi^*\beta=\beta$ 使 $\beta_t=\beta$、$\dot\beta_t=0$，因此 $Y_t=0$、$R_N=K^{-1}\partial_t$。页内坐标在 $0\le t\le2\pi$ 不变，走完后用粘合送到 $\varphi(x)$，所以 $\mathscr P_N=\varphi$，实际时间 $2\pi K$。添入领圈的场还由 $f,g$ 决定，时间是 (32.2) 中的 $\tau_B$，只在外接缝处被要求等于 $2\pi K$，在近书脊可以改为 $2\pi f_0 B/A$，一般不同。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

两模型实际回返在两端都固定，因为外端 $\Delta=0$，内端的 $2\pi$ 或 $4\pi$ 取模也为零。取从外端走向书脊端的径向弧，把外端的角提升定为零。两映射下，弧在内端的角提升分别到达 $2\pi$ 与 $4\pi$，即沿书脊角分别绕一圈与两圈。若两映射存在相对边界同位，径向弧的两个像就存在端点固定的同伦；其角提升的终点应连续而一直落在离散的 $2\pi\mathbb Z$ 内，必须保持不变。因这里的终点不同，故不能相对边界同位。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

由 (31.6)，两个角分别积分为 $2\pi$，所以添入部分的体积为
$$
(2\pi)^2\int_0^1(fg'-gf')\,dr
=(2\pi)^2\left([fg]_0^1-2\int_0^1 g f'\,dr\right).
$$
$g(0)=0,f(1)=1,g(1)=K$，故端点项为 $K$。在领圈中取远离实际两端、满足 $g'>0$ 的一小段（近核心模型的任意正半径小闭段即可），在其中取非负且不恒零的光滑内支函数 $\eta$。改 $g$ 为 $g+\epsilon\eta$，令 $\epsilon>0$ 充分小以保证 $g'\ge0$ 且仍为正所需的量；$f$ 不变，(31.6) 仍正。端点模型不变，但体积的变化是 $-2(2\pi)^2\epsilon\int_0^1f'\eta\,dr>0$，因为 $f'<0$。所以端点数据不足以固定体积。

</div>

## 第三十三章

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

**解 33.1。** $\partial_\xi S=h(q)+\xi$，唯一纤维临界点是 $\xi=-h(q)$，且 $S_{\xi\xi}=1$。代入得 $f=g-h^2/2$，因此生成 $j^1f=(q,dg-h\,dh,g-h^2/2)$。直接从 $\partial_q S=dg+\xi\,dh$ 代入也得到同样斜率。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

**解 33.2。** $\partial_\xi S=q$，其对 $(q,\xi)$ 的导数是 $(1,0)$，满秩一。临界集为 $q=0$，提升为 $(0,\xi,0)$，是固定底点和高度的完整余切纤维。其 $p$ 坐标随 $\xi$ 变化，提升为浸入；底图却恒为 $q=0$，丢掉了唯一的一维。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

**解 33.3。** 纤维临界方程是 $\xi^3+q=0$，且其对 $q$ 的偏导恒为一。代入得
$$
(q,p,z)=(-\xi^3,\xi,-3\xi^4/4).
$$
前沿 $(-\xi^3,-3\xi^4/4)$ 在原点的两个坐标导数都为零；但 $p$ 的导数恒一，所以完整提升在原点不失秩。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

**解 33.4。** $\partial_\xi S=\xi(\xi^2-q)$，其全导数在原点的两个分量 $-\xi$、$3\xi^2-q$ 都为零，不满足满秩一的条件。临界集是直线 $\xi=0$ 和抛物线 $q=\xi^2$ 的并，两者在原点具有不同切线，不能共处于一个局部一维光滑子流形。这不同于上一题的光滑参数曲线仅在前沿投影处失去秩。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

**解 33.5。** 写 $\xi=\eta+q$。新纤维临界条件为 $(\eta+q)^2-q=0$，正是 $\xi^2=q$。以 $\eta$ 固定求 $q$ 偏导，得到 $(\eta+q)^2-(\eta+q)-q$，在临界集上化为 $-\xi$；高度是 $\xi^3/3-q\xi=-2\xi^3/3$。故新的纤维坐标只是 $\eta=\xi-q$，而完整提升仍是原来的 $(q,p,z)$。

</div>

## 第三十四章

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

**解 34.1。** 同一 $q$ 上斜率相同等价于 $d(f_1-f_0)(q)=0$；若还满足 $f_1(q)-f_0(q)>0$，从 $j^1f_0$ 沿 $\partial_z$ 走这段时间就到 $j^1f_1$。若临界值为负，$f_1$ 图在该点的高度比 $f_0$ 图低，不给这个方向的正时长弦，却给一条从 $j^1f_1$ 到 $j^1f_0$ 的正向弦，作用量是该差值的绝对值。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

**解 34.2。** 在 $(q,\xi,\xi)$，两份纤维导数都因 $\Sigma_S$ 的定义而为零，底点偏导的两项相同并相减为零，故它是临界点，$\mathcal D$ 也正好为零。若 $\dim Q>0$，这条对角副本是正维光滑流形。临界函数的梯度沿整个副本为零，求切向导数便看出 Hessian 消掉其切向，因此这些临界点非孤立且不是 Morse 临界点。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

**解 34.3。** 差函数变成 $3+\cos q-\xi^2/2-\eta^2/2$，临界点的纤维变量仍均为零。两弦在 $q=0,\pi$，作用量分别为四和二。底点的 Hessian 分别为 $-1$ 与一，新添两份都是负方向，所以两处的原始 Morse 指标分别为三和二。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

**解 34.4。** $-B_0$ 的负方向只有对应 $B_0$ 的正特征值一的那一份，指标一。$B_1$ 有两个负特征值，指标二。加上底面的二，得到总指标 $2+1+2=5$。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

**解 34.5。** 差函数为 $\mathcal D(q,\xi)=\xi^3/3-q\xi+q$。两偏导是 $1-\xi$ 与 $\xi^2-q$，故唯一临界点为 $(q,\xi)=(1,1)$，对应同底点、相同斜率 $-1$ 的两端。临界值 $1/3>0$，给一条正向弦。该点 Hessian 是
$$
\begin{pmatrix}0&-1\\-1&2\end{pmatrix}.
$$
行列式为 $-1$，两个实特征值异号，故指标为一。

</div>

## 第三十五章

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

**解 35.1。** 在核心，$\alpha=F(0)dz$。因 $d\rho$ 与 $x\,dy-y\,dx$ 在核心都为零，只剩 $d\alpha=2G(0)dx\wedge dy$，所以系数是 $2F(0)G(0)$。当 $F=G=1$ 时为二，然而 $W(r)=2r$ 在零点消失；这个零点只是把直角坐标的面积改写为极坐标时产生的因子 $r$。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

**解 35.2。** $F(\rho)=1-\rho/2+O(\rho^2)$，$G(0)=1$，由 (35.2) 得 $A(0)=1$、$B(0)=1/2$。核心的周期为 $L$，横向返回角是 $L/2$。在 $L=2\pi$ 时旋转半圈，导数为 $-I$。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

**解 35.3。** 在 $r=\pi/2$，有 $W=\pi/2,\ g'=1,\ f'=-1$，故 $A=B=2/\pi$。两个方向周期均是 $2\pi$，沿 $(1,1)$ 绕行的最短时间为 $\pi^2$。在 $r=\pi$，$W=\pi,\ g'=-\pi,\ f'=0$，故 $A=-1,\ B=0$，沿纵向负方向绕行一次，最短周期为 $2\pi$。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

**解 35.4。** 对第一个模型，
$$
2\pi L\int_0^a(r+\sin r\cos r)\,dr=\pi L(a^2+\sin^2a).
$$
标准形式有 $W=2r$，所以其体积是 $2\pi La^2$。两者在 $a\downarrow0$ 的主项相同，因为核心的直角坐标密度都等于二。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

**解 35.5。** 此处 $W=f(r_*)g'(r_*)>0$，所以两个因子非零并同号。$\alpha=f(r_*)\,dz$，核恰是子午盘的切平面，边缘当然是 Legendrian。式 (35.2) 给出纵向速度 $g'/W=1/f(r_*)$；尽管轴向速度非零，角向分量 $-f'/W$ 不必为零。

</div>

## 第三十六章

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

**解 36.1。** 写出 $(f_k',g_k')=a'(\cos\beta_k,\sin\beta_k)+a\beta_k'(-\sin\beta_k,\cos\beta_k)$。前一项与系数向量共线，不贡献行列式；后一项贡献 $a^2\beta_k'$。将 $\beta_0'=2r/(1+r^4)$ 代入即得 (36.2)。再除以 $r$ 得直角坐标密度 $2+2\pi k(1+r^4)\chi'(r)/r$。在核心邻域 $\chi$ 恒为零，形式等于 $dz+x\,dy-y\,dx$，密度恒为二，根本无需在 $r=0$ 除以 $r$。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

**解 36.2。** 角度依次为 $\pi,2\pi,3\pi,4\pi$；严格递增保证每一层只出现一次。此处 $f_k=(-1)^m a$，纵向速度由练习 35.5 为 $(-1)^m/a$，符号依次为负、正、负、正。不能据此断言这些层的角向速度都为零。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

**解 36.3。** 设 $\vartheta=\theta+\pi/2$。两个坐标切向量为 $b_k'(\cos b_k\cos\vartheta,\cos b_k\sin\vartheta,-\sin b_k)$ 与 $(-\sin b_k\sin\vartheta,\sin b_k\cos\vartheta,0)$。其叉积与 $n_k$ 作内积得 $b_k'\sin b_k$。第一次零层满足 $f_k<0$，所以边缘法向为南极，中心是北极，积分归一值为 $(1-(-1))/2=1$。外侧法向再转回，与标准形式的外边界一致；整盘与标准盘之差是零，并不要求内盘积分也为零。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

**解 36.4。** 核心处仍是标准形式；对 $r>0$，$a^2\beta_t'=2r+2\pi t(1+r^4)\chi'>0$。但外边界附近 $\chi=1$，系数在那里旋转角 $2\pi t$。要与原余定向平面场相同，系数必须是原向量的正倍数；在固定振幅下这只发生在整数 $t$。尤其 $t=1/2$ 时虽是同一个无向核，余定向已反转，路径不符合相对边界条件。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

**解 36.5。** 立柱边界上的侧面映射只依赖 $\theta$，故其二维面积拉回为零。整个球面映射的次数就是两个盘带符号的积分之差，也等于粘合球的次数。若存在相对边界同伦，它就是整个柱体内的延拓，球面映射必零同伦、次数零；反过来次数零使球面映射零同伦，沿半径填充这个三维球，即得所需延拓。$n_k,n_j$ 的中心与外边界法向相同，(36.4) 的差为零，因此任意两者都相对外边界同伦。

</div>

<div data-mb-solution="ch36-ex06-answer" data-mb-for="ch36-ex06">

**解 36.6。** 置 $c=\cos\epsilon>0$、$s=\sin\epsilon>0$。推开曲线的 $y_2=s\cos t$，所以落在 $D$ 的候选参数是 $\pi/2$ 与 $3\pi/2$。其中 $y_1=-s\sin t$，故只有 $t=3\pi/2$ 的点 $p=(0,s,-c,0)$ 属于 $D$。用 $q(t,u)=\cos u\,K(t)+\sin u\,\partial_{y_1}$ 参数化盘，$\partial_u$ 在边界指向盘内，所以 $(\partial_tq,\partial_uq)$ 给出诱导边界方向 $T$ 的盘定向。交点处三根向量在 $(x_1,y_1,x_2,y_2)$ 顺序下为 $\partial_tq=(c,0,0,0)$、$\partial_uq=(0,c,s,0)$、$K_\epsilon'=(c,0,0,s)$。把外法向 $p$ 放在首列，有
$$
\det(p,\partial_tq,\partial_uq,K_\epsilon')=-cs(c^2+s^2)=-cs<0.
$$
交点横截，交号是 $-1$，故 $\operatorname{lk}(K,K_\epsilon)=-1$。

</div>

<div data-mb-solution="ch36-ex07-answer" data-mb-for="ch36-ex07">

**解 36.7。** 每次稳定化都使 $\operatorname{tb}$ 降一，旋转数在正、负稳定化下分别增一、减一。由 (36.6)，结果是 $\operatorname{tb}=-1-a-b$、$\operatorname{rot}=a-b$。稳定化保持普通零结的类型，仍有示性数一的 Seifert 盘。式 (36.5) 左边为 $-1-a-b+|a-b|=-1-2\min(a,b)$，等号恰在 $a=0$ 或 $b=0$ 时成立。

</div>

<div data-mb-solution="ch36-ex08-answer" data-mb-for="ch36-ex08">

**解 36.8。** 参数 $t$ 增加时，$\alpha_{\mathrm{std}}(\dot C)=1$。沿 $C(t)=(e^{it},0)$ 有 $W(C(t))=(0,e^{-it})$，所以小推离可取 $C_\epsilon(t)=(\cos\epsilon\,e^{it},\sin\epsilon\,e^{-it})$。全局 $W$ 延伸到任一 Seifert 盘，故用这份推离计算自链绕。补集的坐标是 $z_1$（$|z_1|<1$）与 $z_2/|z_2|$，后者正向绕一圈给正子午圈，因为在 $(1,0)$ 处 $z_2$ 的复坐标方向是 $C$ 的正法向方向。因此 $\operatorname{sl}(C)$ 就是 $C_\epsilon$ 的第二坐标的辐角绕数，为 $-1$。这条正横截零结同样达到 Bennequin 的盘上界。

</div>

<div data-mb-solution="ch36-ex09-answer" data-mb-for="ch36-ex09">

**解 36.9。** 若单位根 $\zeta$ 固定球面上一点，则 $(\zeta-1)z_1=(\zeta-1)z_2=0$。两坐标不同时为零，故 $\zeta=1$。有限群自由作用给光滑商及覆盖映射。乘同一个单位复数保持每一项 $x_jdy_j-y_jdx_j$，故 $\alpha_{\mathrm{std}}$ 是一份商形式的拉回。覆盖是局部微分同胚，商形式满足接触条件。若商中有嵌入过旋盘 $D$，固定一个提升点，盘单连通使其嵌入映射可提升到 $S^3$。提升是单射，因为两个参数点若在提升处相同，则它们在原盘也相同。覆盖为局部微分同胚，所以提升是浸入，而定义域紧使这份单射浸入是嵌入。边界的接触相切条件也随覆盖提升，于是在标准三球面得到过旋盘，违反定理 36.1。故商是紧的。

</div>

<div data-mb-solution="ch36-ex10-answer" data-mb-for="ch36-ex10">

**解 36.10。** 写 $z=\arg z_1$。两个商坐标 $\varphi=mz\pmod{2\pi}$、$u=e^{-iz}z_2$ 在群作用下不变。给定 $(\varphi,u)$，任取 $mz=\varphi$ 的一个解便得 $(z_1,z_2)=\bigl(e^{iz}\sqrt{1-|u|^2},e^{iz}u\bigr)$，其它解恰遍历同一轨道。局部挑选光滑的角度支给出坐标的光滑逆。写 $u=\rho e^{i\vartheta}$，代入 $\arg z_2=z+\vartheta$，球面形式变成
$$
(1-\rho^2)\,dz+\rho^2(dz+d\vartheta)
=\frac{1}{m}(d\varphi+r^2\,d\vartheta),\qquad r=\sqrt m\,\rho.
$$
在足够小的核心实体环面内，取 (36.1) 的 $k=1$ 形式并乘 $1/m$，外领仍与上式相同，故与其余商空间的形式光滑粘合。第一次 $\beta_1=\pi$ 的子午盘是过旋盘。第 36.3 节的固定外领同伦延拓到整个商，给出同一余定向平面场的同伦类。由练习 36.9，原来的商接触结构是紧的，因此两种接触结构不接触同胚。

</div>

## 第三十七章

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

**解 37.1。** $H=-a$ 为常数，$dH=R_\alpha(H)=0$，故 $X_H=-a R_\alpha$。$\beta=\alpha/a$ 的 Reeb 场为 $aR_\alpha$，所以 $X_H=-R_\beta$。原流严格保 $\alpha$，普通体积乘子恒为一；不变加权体积为 $a^{-(n+1)}\alpha\wedge(d\alpha)^n$。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

**解 37.2。** 由 (4.7)，$H_x=H_y=0,H_z=e^z$，故 $X_H=e^z(y\partial_y+\partial_z)$。能量满足 $\dot H=H^2$，所以 $H(t)=H(0)/(1-tH(0))$，在 $t<1/H(0)$ 的最大正向时间内成立；$z(t)=\log H(t)$在该有限时刻趋于正无穷，因此这个非紧模型的流不完备。加权不变体积为 $e^{-2z}dz\wedge dx\wedge dy$，普通体积的变化恰与权重抵消。这说明处处正的 Hamilton 还须结合合适的完备性与有限测度条件才能导出全局回归。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

**解 37.3。** 由 (37.1) 与接触形式拉回公式，正拉回乘子 $H(\phi_T(x))/H(x)=3$，故 $\phi_T^*\alpha=3\alpha$ 在该点，普通体积乘子为 $3^{n+1}$。加权因子在终点变为 $(3|H(x)|)^{-(n+1)}$，乘普通体积的拉回乘子恰回到 $|H(x)|^{-(n+1)}$，总补偿精确。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

**解 37.4。** 此处 $n=1$，加权质量为 $\int_\varepsilon^1z^{-2}dz=\varepsilon^{-1}-1$，而普通体积为 $1-\varepsilon$。截断趋近正则零层时，普通体积保持有界，加权体积却发散，因此不能从局部保存式推出此零层附近存在有限归一化的同一测度。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

**解 37.5。** 闭流形保证自治光滑场完备，$H$ 不为零结合紧性保证加权体积有限且有处处正的密度。在维数至少三时，周期轨道没有内部，若开盆非空，可取其中一个与轨道闭集有正距离的小开球；它测度为正，但趋向周期轨道的点不可能无限返回此球，违反时间一映射的 Poincaré 回归。若 $H$ 具有正则零集，靠近零层的加权质量发散，即使原流完备也不再由同样的有限测度证明邻接零层的非零分支回归；局部不变性本身仍成立。

</div>

## 第三十八章

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

**解 38.1。** 零层 $z=0$，图函数为零，故 (38.4) 给 $Y=y\partial_y$，在整个图上对应 $X_H=y\partial_y$。奇点集为 $y=0$ 的整条 $x$ 轴，其他轨迹保持 $x$ 常数，$y(t)=e^t y(0)$ 且不改变符号。$dH=dz$ 处处非零，零层正则。但在 $y=z=0$ 处 $\alpha=dz$，恰有 $T\Sigma=\ker\alpha$，所以 $X_H$ 消失，并不意味着零层有奇点。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

**解 38.2。** 由 $f_y=y,f_x=x$ 得 $\dot x=y,\ \dot y=y-x$，矩阵为 $\begin{pmatrix}0&1\\-1&1\end{pmatrix}$，迹一、行列式一。特征值 $(1\pm i\sqrt3)/2$ 的实部为正，原点是孤立螺旋源，逆向流则为螺旋汇。散度为 $0+1=1$，与 (38.5) 一致。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

**解 38.3。** 第一例 $\dot x=y,\dot y=y+x$，矩阵迹一、行列式 $-1$，具有一正一负特征值，原点为鞍点。第二例 $\dot x=x/2,\dot y=y/2$，矩阵为 $I_2/2$，行列式 $1/4$，有重复正特征值 $1/2$，原点是各方向均匀膨胀的源。虽然特征值重合，但它不为零，线性场可逆，核为零，故没有整条奇点集。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

**解 38.4。** 原平面场为 $Y=f_y\partial_x+(y-f_x)\partial_y$，由 (38.3)，新场为 $\widehat Y=e^xY$。积函数的散度公式给

$$
\operatorname{div}\widehat Y=e^x\operatorname{div}Y+e^xY(x)
=e^x(1+f_y).
$$

它不必恒正，但 $e^x$ 处处正，所以新旧场有完全相同的有向特征轨迹，只改变行走速度。若新场存在闭的非恒定轨迹，其紧闭轨迹上正因子有正下界与有限上界，原场沿同一曲线也在有限时间完成一圈，违反 38.4。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

**解 38.5。** 维数五意味着 $n=2$，正则零层四维，接触空间也是四维；非零限制 $dH|_\xi$ 的核 $D$ 是三维。非退化辛形式 $d\alpha|_\xi$ 的超平面 $D$ 的辛正交补一维且包含于 $D$，故 $\dim\ker(d\alpha|_D)=1$。三维的 $D$ 是全部同时切于零层与接触平面的允许方向，而其中的唯一退化线才是 $X_H$ 的方向；不能把前者误当作一维流线。

</div>

## 第三十九章

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

**解 39.1。** 在一个底变量时，$d\alpha=dq\wedge dp$。若 $X=a\partial_q+b\partial_p+c\partial_z$，则 $\iota_Xd\alpha=a\,dp-b\,dq$，右端 $H_z\alpha-dH=-(H_q+pH_z)dq-H_pdp$。因此 $a=-H_p,b=H_q+pH_z$。再由 $\alpha(X)=c-pa=H$ 得 $c=H-pH_p$。多变量时对每个 $dq_i,dp_i$ 逐项匹配，第三分量用 $\sum_i p_i a_i$，直接得到 (39.1)。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

**解 39.2。** 此时 (39.2) 为 $u_t=a(t)u+b(t)$。令 $A(t)=\int_0^t a(s)\,ds$，乘积分因子 $e^{-A(t)}$ 后得
$$
u(t,q)=e^{A(t)}\left[u_0(q)+\int_0^t e^{-A(s)}b(s)\,ds\right].
$$
空间求导给 $p=e^{A(t)}du_0(q)$；底速度 $-H_p=0$，动量方程 $\dot p=a(t)p$，高度方程 $\dot z=a(t)z+b(t)$ 均与此解符合，故图保持单值。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

**解 39.3。** 初始梯度为 $-a$，由 (39.3) 得
$$
q_t(a)=(1-t)a,\qquad p_t(a)=-a,\qquad z_t(a)=\tfrac12(t-1)a^2.
$$
首次正的奇异投影时间为一，在所有 $a$ 上 $dq_t/da=1-t$ 都变成零。此时 $q_1=z_1=0$、$p_1=-a$，完整 Legendrian 为 $(0,-a,0)$，导数 $(0,-1,0)$ 非零，所以仍是光滑浸入（事实上嵌入）。它只是整条图变成了不能以底点作坐标的竖直曲线。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

**解 39.4。** 底投影 $q_t:T^n\to T^n$ 在各点微分可逆，所以是局部微分同胚；因定义域紧，像同时开闭且非空，覆盖整个连通环面，且为有限层覆盖。它通过原接触流的底投影与恒等同伦，故有符号拓扑度为一，连通定义域的局部定向号恒定，只可能是正一层。故 $q_t$ 为整体微分同胚。利用逆参数化和 Legendrian 条件 $dz=p\,dq$，高度函数光滑且动量为其导数，即全局单值喷流图。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

**解 39.5。** 特征系给 $\dot q=v(t),\dot p=0,\dot z=0$，因为 $H-p\cdot H_p=-v\cdot p+p\cdot v=0$。令 $V(t)=\int_0^t v(s)\,ds$，则 $q_t(a)=a+V(t)$、$p_t=du_0(a),z_t=u_0(a)$。因此 $u(t,q)=u_0(q-V(t))$，也直接满足 $u_t=-v(t)\cdot d_qu$。底投影始终为环面平移，全局可逆，故不会出现焦散。

</div>

## 第四十章

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

**解 40.1。** 第一式给 $p_t=e^{-\lambda t}p_0$，积分 $\dot q=p_t$ 得 $q_t=a+(1-e^{-\lambda t})p_0/\lambda$。乘高度方程以 $e^{\lambda t}$，得 $(e^{\lambda t}z_t)'=e^{-\lambda t}|p_0|^2/2$，积分得 $z_t=e^{-\lambda t}[u_0(a)+(1-e^{-\lambda t})|p_0|^2/(2\lambda)]$。因此有效时间 $\tau(t)=(1-e^{-\lambda t})/\lambda$，随时间从零增加但永远小于 $1/\lambda$，只有 $t\to\infty$ 才达到该上界。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

**解 40.2。** $u_0''(a)=-2\cos(2\pi a)$，所以 $K=2$。若 $\lambda=1<K$，(40.4) 给首次图投影奇异时间 $t_*=-\log(1-1/2)=\log2$。若 $\lambda=2=K$，每个有限时刻 $\tau(t)=(1-e^{-2t})/2<1/2$，投影微分严格可逆，焦散阈值只在无限远逼近，不会在有限时间发生。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

**解 40.3。** 最小化函数为 $c a^2/2+(q-a)^2/(2\tau)$，导数为 $ca+(a-q)/\tau$，故唯一极小点 $a=q/(1+c\tau)$。代回得 $Q_\tau u_0=cq^2/[2(1+c\tau)]$；折扣解为 $u(t,q)=e^{-\lambda t}cq^2/[2(1+c\tau(t))]$。令 $b(t)=e^{-\lambda t}c/(1+c\tau(t))$，由 $\tau'=e^{-\lambda t}$ 得 $b'=-\lambda b-b^2$。又 $u=bq^2/2$、$u_q=bq$，故 $u_t+u_q^2/2+\lambda u=q^2(b'+b^2+\lambda b)/2=0$，直接核对了方程。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

**解 40.4。** 对常函数 $c$，最小值在 $a=q$ 时为 $c$，故 $Q_\tau c=c$、$S_t c=e^{-\lambda t}c$；对 $d$ 同理。所以 $\|S_t c-S_t d\|_\infty=e^{-\lambda t}|c-d|$，当 $c\ne d$ 时收缩界恰达到，不能一般再减小系数。复合时常数仍为常数，$S_sS_t c=e^{-\lambda s}e^{-\lambda t}c=S_{s+t}c$，核对半群关系。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

**解 40.5。** 对覆盖空间上的平移向量 $d$，把候选统一平移（取 $q+d$ 的候选为 $a+d$），二次项保持不变，而 $f(a+d)-f(a)$ 绝对值不超过 $L|d|$，所以 $|Q_\tau f(q+d)-Q_\tau f(q)|\le L|d|$，取环面的最短提升即得同一 Lipschitz 界。动态规划一步的最小点 $b_h$ 与候选 $q$ 比较有 $v(\tau-h,b_h)+|q-b_h|^2/(2h)\le v(\tau-h,q)$；右左两函数值之差不超过 $L|q-b_h|$，故除去非零距离（为零时结论显然）得 $|q-b_h|\le2Lh$。此界保证真实最小点随 $h\downarrow0$ 落在测试接触点的邻域且差商有界，因而下接触的不等式适用于它，并能抽取有限的极限特征速度。

</div>

## 第四十一章

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

**解 41.1。** $1^2=1$，$(e^{i\pi/3})^3=e^{i\pi}=-1$，最后一项零，故 $F=0$。沿加权流，各坐标乘正因子 $e^{t/a_j}$，不会引入或消除零坐标，且多项式整体乘 $e^t$ 仍为零。该点归一化后的支撑为权重二、三，故最短周期 $\pi\operatorname{lcm}(2,3)=6\pi$。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

**解 41.2。** $d(x\,dy-y\,dx)=2dx\wedge dy$，所以 $d\alpha=\sum_j a_jdx_j\wedge dy_j$。在 $R$ 上的 $dx_j,dy_j$ 读数分别为 $-2y_j/a_j,2x_j/a_j$，代入 $\alpha$ 得各项 $\lvert z_j\rvert^2$，总和为一。收缩第 $j$ 项得 $-2(y_jdy_j+x_jdx_j)$，求和即 $-d\rho$。若形式翻倍为 $2\alpha$，原来 $R$ 的读数变为二，不再满足 Reeb 归一化；改为 $R/2$，对新形式的读数仍为一，且收缩新外微分仍在链切空间为零，故 Reeb 场改成 $R/2$。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

**解 41.3。** 最大公因数二，故两圆；最小公倍数三十，周期 $30\pi$。第一角绕五圈、第二角绕三圈。再加入权重十五，$\operatorname{lcm}(6,10,15)=30$，因此全支撑点的最短周期仍为 $30\pi$，虽加入了坐标但统一周期没有增大。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

**解 41.4。** $N=4$，实维数 $2N-3=5$。任何非空支撑均只含权重三，且至少两个，所以最小公倍数必为三，各点最短正周期皆 $3\pi$。若有 $0<T<3\pi$ 的周期，则任一非零坐标需 $T/(3\pi)$ 为正整数，矛盾。支撑的差异不能改变相同权重的最小公倍数。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

**解 41.5。** $\sum_j z_j^2=0$ 的实、虚部分别是 $\|x\|^2-\|y\|^2=0$、$2x\cdot y=0$。加上 $\|x\|^2+\|y\|^2=1$，得两向量正交且各长 $1/\sqrt2$。映射 $z\mapsto(\sqrt2 x,\sqrt2 y)=(u,v)$ 是到有序正交单位二标架的光滑双射，逆为 $(u,v)\mapsto(u+iv)/\sqrt2$。因所有权重二，Reeb 流乘 $e^{it}$，二标架变为 $(u\cos t-v\sin t,u\sin t+v\cos t)$，即在自身张成的有向平面内转动，周期 $2\pi$。

</div>

## 第四十二章

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

**解 42.1。** $q=6$ 时 $I=\{1,2\}$，维数一，非退化；$q=12$ 时 $I=\{1,2,3\}$，维数三，退化；$q=15$ 时 $I=\{2,4\}$，维数一，非退化；$q=60$ 时四个权重都整除，维数五，退化。$T/\pi=7/2$ 不可能为正整数，因此 $I$ 为空、无轨道返回。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

**解 42.2。** $T_0=6\pi$，第三坐标相位角 $2T/5$。第 $2$ 次为 $e^{\pm 24\pi i/5}=e^{\pm4\pi i/5}$，非退化；第 $5$ 次时间为 $30\pi$，所有权重整除 $q=30$，故固定集是三维整张链，接触返回在二维空间上恒等，两个特征值均一，退化；第 $6$ 次为 $e^{\pm72\pi i/5}=e^{\pm2\pi i/5}$，非退化。这里简单周期最小，但退化只由实际覆盖时间决定。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

**解 42.3。** $q=2$ 时只有两份权重二满足条件，固定集是一维两坐标链；最大公因数二给两条圆分支。各圆自身的接触空间是零维，原链的接触返回由另外两份权重三的复平面组成，实维数四。每份旋转的 $\det(I_2-R)=4\sin^2(2\pi/3)=3$，乘积九。$q=6$ 时全四个坐标均进入固定集，即整张五维链；固定集接触空间实维数四，返回恒等，完整 $\det(\mathrm{id}-P_T)=0$。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

**解 42.4。** 由 (42.1)，非空固定集本身是 $m=\lvert I(T)\rvert$ 个坐标的 Brieskorn 链，维数 $2m-3$，其限制一形式是接触形式，故限制 $d\alpha$ 的核为一维 Reeb 方向，秩即 $2m-4$。若某 $j\in I(T)$ 恰有 $z_j=0$，则由 $a_j\ge2$，(42.2) 的约束对该坐标变化都不敏感，该坐标的整个复方向位于 $T_z\mathcal N_T$（甚至在 $\xi_{T,z}$ 中），导数相位仍为一。不是补方向；只有不属于 $I(T)$ 的坐标才给补方向。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

**解 42.5。** 权重四、六的最小公倍数十二，周期 $12\pi$，首次退化覆盖次数 $9/\gcd(9,12)=3$；权重四、九的最小公倍数三十六，$36\pi$，因六整除三十六，第一次就退化；权重六、九的最小公倍数十八，$18\pi$，首次退化覆盖次数 $4/\gcd(4,18)=2$。$q=12$ 与 $q=18$ 均只有相应两指标进入固定集，维数一；$q=36$ 三个指标全进入，维数三。在 $q=36$ 的固定集，之前周期 $12\pi,18\pi$ 的轨道以三次、二次覆盖返回，所以完整固定集不等同于全部轨道具有最短周期 $36\pi$ 的集合。

</div>

## 第四十三章

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

**43.1 解。** 对 $\rho=3/4$，正时间不足一圈，没有内部交叉，起点贡献 $+1$，故指数 $1$。对 $\rho=7/4$，在 $t=4/7$ 恰转一圈，有一个内部正定交叉贡献 $+2$，指数 $3$。对 $\rho=-5/4$，在 $t=4/5$ 恰转负一圈，内部负定贡献 $-2$；起点贡献 $-1$，指数 $-3$。均与 (43.4) 一致。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

**43.2 解。** $A=\operatorname{diag}(\eta,-\eta)$，$\omega(v,Av)=-2\eta xy$，形式矩阵为
$\begin{pmatrix}0&-\eta\\-\eta&0\end{pmatrix}$，特征值为 $\eta,-\eta$。因 $\eta\ne0$，正负各一，符号差恒为零。$t>0$ 时 $e^{\eta t},e^{-\eta t}$ 都不等于一，所以无其他交叉。将 $\eta$ 换为 $-\eta$ 仍满足这两条，指数不变且为零。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

**43.3 解。** 两分量分别为正、负 $3/2$ 圈旋转。零时刻交叉空间为四维，交叉形式签名 $(2,2)$，贡献零。唯一内部交叉发生在 $t=2/3$，两块同步到达恒等，交叉空间同样四维，签名仍是 $(2,2)$，贡献零且非退化。末端两个分量均为负恒等，无特征值 $1$，所以指数为零。这也等于 $3+(-3)$。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

**43.4 解。** $C(0)=C(1)=I$，新的路径为 $R(2\pi(\rho-k)t)$，所以末端矩阵不变。因 $\rho-k$ 仍非整数，新指数为 $2\lfloor\rho-k\rfloor+1=\mu_{\rm CZ}(\Psi)-2k$。差值来自随时间旋转的标架而非固定辛共轭。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

**43.5 解。** 初始 $A(0)=-\pi J+\operatorname{diag}(\eta,-\eta)$，交叉形式为 $-\pi(x^2+y^2)-2\eta xy$。对 $0<\eta<\pi$，两特征值 $-\pi\pm\eta$ 均负，所以起点贡献 $-1$。迹为 $2\cos(\pi t)\cosh(\eta t)$，与正半圈情形一致，故同样由 $\frac d{dt}\log(\cos(\pi t)\cosh(\eta t))<0$（$0<t<1/2$）及后半段余弦非正，排除内部交叉。末端特征值为 $-e^{\pm\eta}$，非退化，指数是 $-1$。

</div>

## 第四十四章

<div data-mb-solution="ch44-ex01-answer" data-mb-for="ch44-ex01">

**44.1 解。** 两轴一次遍历的作用量为 $\pi$ 和 $\sqrt2\pi$。因 $a/b=1/\sqrt2$、$b/a=\sqrt2$，其整数部分为 $0,1$。沿轴常标架指数分别为 $1,3$；由 (44.6) 全局标架都多出 $2$，所以分别为 $3,5$。

</div>

<div data-mb-solution="ch44-ex02-answer" data-mb-for="ch44-ex02">

**44.2 解。** 第一轴条件是 $2k/5$ 为整数，最早 $k=5$；第二轴条件是 $5k/2$ 为整数，最早 $k=2$。第一轴 $k=4$ 时整数部分为 $\lfloor8/5\rfloor=1$，全局指数 $8+2+1=11$。第二轴 $k=1$ 时整数部分 $\lfloor5/2\rfloor=2$，全局指数 $2+4+1=7$。两条最早退化遍历都不代入普通指数公式。

</div>

<div data-mb-solution="ch44-ex03-answer" data-mb-for="ch44-ex03">

**44.3 解。** $\bar w_1(-\bar w_2)+\bar w_2\bar w_1=0$，所以 Hermite 内积的实部和虚部均零，分别保证切向与 $\alpha_0=0$。在 $S^3$ 有 $|E|^2=|w_1|^2+|w_2|^2=1$；标准辛形式 $\omega(v,Jv)=|v|^2$，限制到接触平面即 $d\alpha_0(E,JE)=1$。长度恒为一，故任何点（含两轴）都不会消失。

</div>

<div data-mb-solution="ch44-ex04-answer" data-mb-for="ch44-ex04">

**44.4 解。** 由 (44.6)，$k=1,2,3,4$ 时 $\lfloor k\sqrt2\rfloor=1,2,4,5$，指数分别为 $5,9,15,19$。平均指数为 $2(1+\sqrt2)$；每个差精确等于 $1-2\{k\sqrt2\}$，因 $\sqrt2$ 无理故严格在 $(-1,1)$ 中。亦可数值核对差约为 $0.172,-0.657,0.515,-0.314$。

</div>

<div data-mb-solution="ch44-ex05-answer" data-mb-for="ch44-ex05">

**44.5 解。** 比值 $a/b,b/a$ 不变，因此各遍历的非退化条件不变，两类指数公式不变，平均指数也不变。作用量 $k\pi a,k\pi b$ 各乘以 $c$。于是 (44.8) 中的共同平均指数作用量比率除以 $c$，与 $\frac2\pi(1/(ca)+1/(cb))$ 一致。

</div>

## 第四十五章

<div data-mb-solution="ch45-ex01-answer" data-mb-for="ch45-ex01">

**45.1 解。** $c_\tau=2+1=3$，$Q_\tau=2\cdot2\cdot1=4$。第一轴两重的指数分别为 $2\lfloor1/\sqrt2\rfloor+1=1$、$2\lfloor2/\sqrt2\rfloor+1=3$，第二轴一次为 $2\lfloor\sqrt2\rfloor+1=3$，CZ 总和七。因此 $I=3+4+7=14$，作用量 $2+\sqrt2$。

</div>

<div data-mb-solution="ch45-ex02-answer" data-mb-for="ch45-ex02">

**45.2 解。** 低于 $2+\sqrt2$ 的矩形部分有 $(0,0),(1,0),(2,0),(0,1),(1,1)$。矩形外还有 $(3,0)$ 因 $3<2+\sqrt2$，以及 $(0,2)$ 因 $2\sqrt2<2+\sqrt2$。没有其他点：$m\ge4$ 或 $n\ge3$ 都超出阈值，而 $(1,2)$ 也超过阈值。总计七，故 $I=2\cdot7=14$。

</div>

<div data-mb-solution="ch45-ex03-answer" data-mb-for="ch45-ex03">

**45.3 解。** 全局标架下接触丛全局平凡，所以 $c_{\rm glob}=0$，比沿轴标架少 $m+n$。由于两个轴的全局推离各带一圈负链接，而交叉链接不变，$Q_{\rm glob}=2mn-m^2-n^2$，比沿轴标架少 $m^2+n^2$。各 $k$ 重 CZ 指数比沿轴标架多 $2k$，所以累加项多 $m(m+1)+n(n+1)$。总差为 $-(m+n)-(m^2+n^2)+m(m+1)+n(n+1)=0$，确实独立。

</div>

<div data-mb-solution="ch45-ex04-answer" data-mb-for="ch45-ex04">

**45.4 解。** $B<A<2B$。前三个作用量依次为零、$B$、$A$，因为 $2B>A$ 且任何涉及两条非零次数的混合项更大。因此分次零、二、四分别对应 $\varnothing,\gamma_2,\gamma_1$。由 (45.5) 亦可核对 $I(0,1)=2$，$I(1,0)=2(1+\lfloor A/B\rfloor)=4$。

</div>

<div data-mb-solution="ch45-ex05-answer" data-mb-for="ch45-ex05">

**45.5 解。** 若 $A/B$ 有理，则两个旋转角具有共同整数周期，两个坐标都非零的点也可以闭合，出现整族闭轨道；坐标圆的某些多重遍历达到整数转角并发生退化。因而不满足 ECH 的非退化轨道集构造条件，链群也不再只有此前的两个简单允许轨道类型。作用量还可能重复，使格点严格排序时同一条直线上出现多个格点。因此不能直接沿用普通 CZ 指数公式或 (45.6) 的唯一边界格点分析，须使用退化形式的适当推近/过滤定义。

</div>

## 第四十六章

<div data-mb-solution="ch46-ex01-answer" data-mb-for="ch46-ex01">

**46.1 解。** 每个作用量 $dC$ 的重数是 $d+1$，因为有 $m=0,\ldots,d$ 及 $n=d-m$ 共 $d+1$ 个格点。因此从零开始的十项是 $0,C,C,2C,2C,2C,3C,3C,3C,3C$，对应 $d=0,1,2,3$ 的重数一、二、三、四。

</div>

<div data-mb-solution="ch46-ex02-answer" data-mb-for="ch46-ex02">

**46.2 解。** 前六项为 $0,1,\sqrt2,2,1+\sqrt2,2\sqrt2$。对应格点依次 $(0,0),(1,0),(0,1),(2,0),(1,1),(0,2)$；在这六项前不存在其他格点，因为 $m\ge3$ 或 $n\ge3$ 的最小作用量均大于 $2\sqrt2$，而 $(2,1),(1,2)$ 也超出。上一章 (45.6) 给分次依次 $0,2,4,6,8,10$。

</div>

<div data-mb-solution="ch46-ex03-answer" data-mb-for="ch46-ex03">

**46.3 解。** 若 $Ax+By\le L$ 且 $x,y\ge0$，取整数左下角 $(\lfloor x\rfloor,\lfloor y\rfloor)$，其作用量不大于原点所处的线性函数值，故被计入；该单位方块包含原点 $(x,y)$。反过来任意被计入的方块中的点为 $(m+s,n+t)$，$0\le s,t<1$，其线性函数值为 $mA+nB+sA+tB<L+A+B$，故被大三角形包含。方块总面积即格点数，给两边面积界。有理比值时，多格点可具有同一作用量；若 $c_k$ 落在一个重复块的中间，则 $N(c_k)$ 等于该重复块末项的序号加一，而不是 $k+1$。

</div>

<div data-mb-solution="ch46-ex04-answer" data-mb-for="ch46-ex04">

**46.4 解。** $AB=4\sqrt2$，故领先项为 $\sqrt{8\sqrt2}\sqrt k$；次领先常数为 $-(2+2\sqrt2)/2=-(1+\sqrt2)$。由于 $\operatorname{Vol}(E)=AB/2=2\sqrt2$，四倍体积为 $8\sqrt2$，恰等于领先项系数的平方。

</div>

<div data-mb-solution="ch46-ex05-answer" data-mb-for="ch46-ex05">

**46.5 解。** 值为整数 $d$ 的块含 $d+1$ 个项，从其前各块共含 $1+2+\cdots+d=d(d+1)/2$ 项可知块起点零基序号 $k_0=d(d+1)/2$，末项 $k_1=d(d+1)/2+d=d(d+3)/2$。因此 $c_{k_0}-\sqrt{2k_0}=d-\sqrt{d^2+d}\to-1/2$，而 $c_{k_1}-\sqrt{2k_1}=d-\sqrt{d^2+3d}\to-3/2$，由有理化分子或平方根展开直接得到两个不同极限。故整体误差不收敛，确实需要次领先式的无理比值条件。

</div>

## 第四十七章

<div data-mb-solution="ch47-ex01-answer" data-mb-for="ch47-ex01">

**47.1 解。** 对 $K=1,2,3,4,5,6$，分别用 $x$ 从一到 $K$ 算代价 $x+2\lceil K/x\rceil$，其最小值依次为 $3,4,5,6,7,7$。减去 $A+B=3$，得容量 $0,1,2,3,4,4$。例如 $K=6$ 时 $(x,y)=(3,2)$ 代价七，且其他候选不小于七。

</div>

<div data-mb-solution="ch47-ex02-answer" data-mb-for="ch47-ex02">

**47.2 解。** $1\le x\le\lfloor(10-3)/1\rfloor=7$；对应的最大 $y=\lfloor(10-x)/3\rfloor$ 依次为 $3,2,2,2,1,1,1$，乘积依次为 $3,4,6,8,5,6,7$。故 $H(10)=8$。第十七容量需要 $K=18$，若容量至多六则加 $A+B=4$ 后的预算 $L_K\le10$，但该预算仅能承载八个格点，故不可能，$c_{17}>6$。

</div>

<div data-mb-solution="ch47-ex03-answer" data-mb-for="ch47-ex03">

**47.3 解。** 对 $k=80$，$K=81$，所以 $c_{80}=2(18-2)=32$。对 $k=81$，$K=82$，$18<2\sqrt{82}<19$，故 $c_{81}=2(19-2)=34$。差为二，说明相邻容量并不总是相等。

</div>

<div data-mb-solution="ch47-ex04-answer" data-mb-for="ch47-ex04">

**47.4 解。** 体积障碍给 $C\ge\sqrt{2\cdot1\cdot(3/2)}=\sqrt3$，第二容量给 $C\ge2$，故必要条件为 $C\ge2$，比体积更强。若 $C\ge A+B=5/2$，包含映射可直接使用。于是 $C<2$ 不可能，$C\ge5/2$ 已证明可行，对于 $2\le C<5/2$ 本章没有给出完整的可否嵌入判决。

</div>

<div data-mb-solution="ch47-ex05-answer" data-mb-for="ch47-ex05">

**47.5 解。** $AB=10,K=100$，式 (47.8) 给 $20\sqrt{10}-7\le c_{99}<20\sqrt{10}$。相应体积是十，首项平方除序号的极限是四倍体积即四十。

</div>

## 第四十八章

<div data-mb-solution="ch48-ex01-answer" data-mb-for="ch48-ex01">

**48.1 解。** 利用 $BK=Ax_0^2$ 和 $2\sqrt{ABK}=2Ax_0$，
$Ax+B K/x-2\sqrt{ABK}=A(x+x_0^2/x-2x_0)=A(x-x_0)^2/x$。若 $|x-x_0|\le D$ 且 $x_0>D$，则 $x\ge x_0-D>0$、分子不超过 $AD^2$，所以有题设上界，且对固定 $D$ 当 $K\to\infty$ 时趋零。

</div>

<div data-mb-solution="ch48-ex02-answer" data-mb-for="ch48-ex02">

**48.2 解。** 代入 $AB=\sqrt3$，得
$c_k=2\,3^{1/4}\sqrt k-(1+\sqrt3)+o(1)$。证明只要求给定误差 $\varepsilon$ 后，从每个起始相位的某个统一有限前缀中找一个合适的无理旋转相位；由稠密性与紧圆可得这种有限网。网长可依 $\varepsilon$ 增大，但在令 $K\to\infty$ 时已固定，无需其对误差的显式增长速率，故不要求连分数逼近估计。

</div>

<div data-mb-solution="ch48-ex03-answer" data-mb-for="ch48-ex03">

**48.3 解。** $A=6=2\cdot3,B=10=2\cdot5$，故 $\delta=2,a=3,b=5$。由 (48.5) 余量下极限零、上极限二。选 $K_j=15j^2$，对应 $x=5j,y=3j$，乘积恰为 $K_j$，价为 $6\cdot5j+10\cdot3j=60j=2\sqrt{60\cdot15j^2}$，达到连续下界，所以 $R_{K_j}=0$。

</div>

<div data-mb-solution="ch48-ex04-answer" data-mb-for="ch48-ex04">

**48.4 解。** 连续最优 $x=N/(2a)=15$，且同余 $2x\equiv60\pmod3$ 要求 $x\equiv0\pmod3$，所以恰可取 $x=15,y=(60-30)/3=10$，乘积为一百五十。引理的上界 $60^2/(4\cdot2\cdot3)=150$ 取等，下界是 $150-(2\cdot3)/4=148.5$，实际值满足双边界。

</div>

<div data-mb-solution="ch48-ex05-answer" data-mb-for="ch48-ex05">

**48.5 解。** 由 (47.6)，$R_K=a(\lceil2\sqrt K\rceil-2\sqrt K)$。在 $K=j^2$ 时正好为零；在 $K=j^2+1$ 时，$2j<2\sqrt{j^2+1}<2j+1$ 对 $j\ge1$ 成立，因此 $R_K=a(2j+1-2\sqrt{j^2+1})\to a$。当 $k=K-1\to\infty$，首项 $2a\sqrt{k}$ 与 $2a\sqrt K$ 的差趋零，所以 $c_k-2a\sqrt k$ 的两列极限为 $-2a,-a$，即 (48.5) 的正方特例。

</div>

## 第四十九章

<div data-mb-solution="ch49-ex01-answer" data-mb-for="ch49-ex01">

**49.1 解。** 两边向量为 $(1,-1),(3,-2)$，矩形支撑 $h_\Omega(v,u)=2v+3u$，总长度 $(2+3)+(4+9)=18$。同截距矩形 $x=4,y=3$ 的路径长度同为 $2\cdot3+3\cdot4=18$。但原路径的斜率先 $-1$ 后 $-2/3$，反而增加，不满足上边界凸下闭格多边形所需的斜率不增；故该两折线并非第 49 章优化中的合法凸整路径。这也说明对边计算长度本身与能否用于容量优化是不同条件。

</div>

<div data-mb-solution="ch49-ex02-answer" data-mb-for="ch49-ex02">

**49.2 解。** 单位正方形格点为 $(0,0),(1,0),(0,1),(1,1)$。删去唯一在 $u+v$ 最大的 $(1,1)$，其余三点凸包为 $\{x,y\ge0:x+y\le1\}$，恰三个格点且下闭性保持，长度不增。若删原点，剩余点例如 $(1,0)$ 的逐坐标较小格点 $(0,0)$ 已不存在，因此下闭性失效，不是容许的削角。

</div>

<div data-mb-solution="ch49-ex03-answer" data-mb-for="ch49-ex03">

**49.3 解。** 预算 $C$ 对应计数集合 $\{(m,n)\in\mathbb Z_{\ge0}:2m+3n\le C\}$。作用量升序起始为 $0,2,3,4,5,6,6,\ldots$；其中六由 $(3,0),(0,2)$ 两点同时取得，必须按两项计数。由 (49.7)–(49.6)，$c_0,\ldots,c_5$ 即 $0,2,3,4,5,6$（再下一项仍是六）。

</div>

<div data-mb-solution="ch49-ex04-answer" data-mb-for="ch49-ex04">

**49.4 解。** 极端非负上边界顶点为 $(2,1/2)$ 与 $(3/2,1)$，对于所需正权法向只需比较二者。故 $h_\Omega(1,1)=5/2$，$h_\Omega(1,2)=7/2$（在 $(3/2,1)$ 取得），$h_\Omega(2,1)=9/2$（在 $(2,1/2)$ 取得）。截距 $a=2,b=1$，得 $c_1=1$，$c_2=\min(4,2,5/2)=2$，$c_3=\min(6,3,3,7/2,9/2)=3$。此例的早期容量受较短截距限制，而不是截角支撑值独自决定。

</div>

<div data-mb-solution="ch49-ex05-answer" data-mb-for="ch49-ex05">

**49.5 解。** 可取轴上长度 $k$ 的格线段，当在横轴上时有 $k+1$ 个格点，费用 $bk$，在竖轴上费用 $ak$。取较小者即得 $c_k\le k\min(a,b)$。若某路径费用 $\ell\le k\min(a,b)$，则各边费用至少为 $av$、$bu$，相加得 $ay\le\ell,bx\le\ell$，故 $0\le x\le\lfloor k\min(a,b)/b\rfloor$、$0\le y\le\lfloor k\min(a,b)/a\rfloor$，截距候选有限。

</div>

## 第五十章

<div data-mb-solution="ch50-ex01-answer" data-mb-for="ch50-ex01">

**50.1 解。** $\mathcal A=5,C=1/2+1/3=5/6$。代入精确下界和上界，

$$
 2\left(\sqrt{500+625/36}-25/6\right)
 \le c_{100}\le2\sqrt{505}.
$$

对应首项为 $2\sqrt{5k}$，容量平方除以 $k$ 的极限为 $4\mathcal A=20$。这些是对给定任一符合假设的力矩区域的统一界，而不是具体的精确格路径值。

</div>

<div data-mb-solution="ch50-ex02-answer" data-mb-for="ch50-ex02">

**50.2 解。** $P+t\Omega=[0,x+ta]\times[0,y+tb]$，面积 $xy+t(bx+ay)+t^2ab$。故 $\ell_\Omega=2V(P,\Omega)=bx+ay$。由算术几何平均 $bx+ay\ge2\sqrt{abxy}=2\sqrt{|\Omega||P|}$，两矩形都非退化时等号当且仅当 $bx=ay$，即 $x/a=y/b$，它们等比相似，和一般混合面积等号判据完全相符。

</div>

<div data-mb-solution="ch50-ex03-answer" data-mb-for="ch50-ex03">

**50.3 解。** 路径向量为 $(3,-1),(2,-2),(0,-1)$，斜率依次为 $-1/3,-1,-\infty$，合法。两轴总格段数 $5+4=9$，路径格段数 $1+2+1=4$，故边界格点数 $B=13$。用两个梯形的面积和，得到 $|P|=3(4+3)/2+2(3+1)/2=21/2+4=29/2$；竖段没有额外面积。Pick 公式给 $L=29/2+13/2+1=22$。且 $B=13\le2(x+y)=18$。这里边界格点只按格段数累计，不会重复计路径与轴的共享顶点。

</div>

<div data-mb-solution="ch50-ex04-answer" data-mb-for="ch50-ex04">

**50.4 解。** 由上界 $c_k\le2\sqrt{\mathcal A(k+1)}=O(\sqrt k)$，最优路径的截距满足 $x_k\le c_k/b$、$y_k\le c_k/a$，从而 $x_k+y_k=O(\sqrt k)$。若退化在轴上，恰有 $L=k+1=x_k+y_k+1$，即 $k=x_k+y_k$，在大 $k$ 矛盾。故大 $k$ 可用 Pick 定理 $|P_k|=k-B(P_k)/2$，又 $B(P_k)\le2(x_k+y_k)=O(\sqrt k)$，所以 $0\le1-|P_k|/k=O(k^{-1/2})$。这个相对面积结论不需要证明混合面积的等号刚性，只有更强的 Hausdorff 形状极限需要它。

</div>

<div data-mb-solution="ch50-ex05-answer" data-mb-for="ch50-ex05">

**50.5 解。** 三角形面积 $\mathcal A=2\cdot8/2=8$，故最终缩放为 $1/\sqrt8$ 倍的原三角形，轴截距为 $2/\sqrt8=1/\sqrt2$、$8/\sqrt8=2\sqrt2$，面积恰一。有限 $k$ 的格点预算要求恰有 $k+1$ 点，甚至可能需要在某个斜率的整线上删掉部分共线格点。格点凸包的上边界于是可由多条边组成，或较小序号只退化为一条轴线段。这与宏观极限中的单条斜边并不矛盾。

</div>

## 第五十一章

<div data-mb-solution="ch51-ex01-answer" data-mb-for="ch51-ex01">

**51.1 解。** $k=0$ 仅零高度，容量零；$k=1$ 相当于只取一个高度一，最大三；$k=2$ 可取 $(1,1)$，得五；$k=3$ 可取 $(0,2)$，得六，优于 $(1,1)$ 及 $(2,0)$；$k=4$ 可取 $(1,2)$，得八，优于 $(2,1)$ 的七。所有更高的候选成本超过各自预算。故序列 $0,3,5,6,8$。

</div>

<div data-mb-solution="ch51-ex02-answer" data-mb-for="ch51-ex02">

**51.2 解。** $S=8=3\cdot2+2$，分配为 $(2,3,3)$ 的任意重排最便宜，成本 $3+6+6=15$。再增一高度需 $3T_3=18$，故 $k=15$ 时最大总高度八，容量八，与 (51.5) 的 $q=2,s=2$ 一致。

</div>

<div data-mb-solution="ch51-ex03-answer" data-mb-for="ch51-ex03">

**51.3 解。** $T_3+T_2=6+3=9=T_D+D$，故可行。目标值 $2\cdot3+5\cdot2=16$，(51.6) 给 $C\ge16/3$。但两个球真正的装填参数下确界由 51.3 节为 $a_1+a_2=7$，这组数值条件不是最紧的那组；$D=1,j_1=j_2=1$ 给较强条件。

</div>

<div data-mb-solution="ch51-ex04-answer" data-mb-for="ch51-ex04">

**51.4 解。** $r=9=3^2,a=2$，定理 51.2 给临界参数 $C=3a=6$。源总体积九乘单球体积 $a^2/2=2$，等于十八；目标体积 $6^2/2=18$。容量全表比较已在此值满足，使用所述装填输入可进入任意稍大的球，但这里不要求临界闭边界实际可嵌。

</div>

<div data-mb-solution="ch51-ex05-answer" data-mb-for="ch51-ex05">

**51.5 解。** $S=9=4\cdot2+1$，最便宜是 $(3,2,2,2)$，成本 $4T_2+3=15$。目标 $D=4$ 的末序号为 $T_4+4=14$，故超出预算一。任意更不平衡的高度分配成本只会更大。

</div>

## 第五十二章

<div data-mb-solution="ch52-ex01-answer" data-mb-for="ch52-ex01">

**52.1 解。** $A=\sqrt{1+4+4}=3,S=5,\delta=1$，参数整数最大公因数一。故 $c_k=3\sqrt{2k}+O(1)$，而 $c_k-3\sqrt{2k}$ 的下、上极限分别为 $-5/2-1=-7/2$ 与 $-5/2$，由 (52.7) 不能得到唯一的次项常数。

</div>

<div data-mb-solution="ch52-ex02-answer" data-mb-for="ch52-ex02">

**52.2 解。** 比值 $2/\sqrt3$ 无理，$A=\sqrt7,S=2+\sqrt3$。故 $c_k=\sqrt{14k}-(2+\sqrt3)/2+o(1)$。源辛体积为 $4/2+3/2=7/2$，容量平方除以序号趋十四，恰为四倍源体积。

</div>

<div data-mb-solution="ch52-ex03-answer" data-mb-for="ch52-ex03">

**52.3 解。** $k=2T_q=q(q+1)$，两球最佳分配 $(q,q)$，所以容量 $2q$。有 $2q-2\sqrt{q(q+1)}=-2q/(q+\sqrt{q(q+1)})\to-1$。参数组 $A=\sqrt2,S=2,\delta=1$，这是公式 (52.7) 的上极限。

</div>

<div data-mb-solution="ch52-ex04-answer" data-mb-for="ch52-ex04">

**52.4 解。** 由 (52.4) 只需 $2(R_k/A)\varepsilon\ge100$，即 $R_k\ge50A/\varepsilon$。还必须检验修正点在格 $(\mathbb Z_{\ge0}+1/2)^r$，除整数修正保持半整数外，需所有坐标至少 $1/2$。因为 $x_{k,i}=R_ka_i/A$，若每个偏差坐标绝对值至多十，则 $x_{k,i}\ge10+1/2$ 也是保证坐标条件的充分界。

</div>

<div data-mb-solution="ch52-ex05-answer" data-mb-for="ch52-ex05">

**52.5 解。** $\delta=2$，原始整数参数 $(3,5,7)$ 公因数一。$A=\sqrt{36+100+196}=\sqrt{332}=2\sqrt{83}$，$S=30$。若 $\omega_k\to1$，则最终 $\omega_k\ge1/2$，定理 52.2 证明中的 Bézout 修正可使目标恰为 $U_k-\omega_k$ 且偏差长度一致有界。由于这一余量固定为正，(52.4) 左端因 $R_k$ 增大而压过有界的偏差平方，所以最终可行。于是 $D_k=\omega_k\to1$，是 $[0,2]$ 内的一种中间余量。

</div>

## 第五十三章

<div data-mb-solution="ch53-ex01-answer" data-mb-for="ch53-ex01">

**53.1 解。** 由接触框架 $\lambda_c=\lambda_S+tb\,\mu=\lambda_S-4\mu$，接触 $(-1)$ 手术再减一条子午线，得到普通整数框架 $b=-5$，新填入实心环面的子午线为 $\lambda_S-5\mu$。

</div>

<div data-mb-solution="ch53-ex02-answer" data-mb-for="ch53-ex02">

**53.2 解。** 三次稳定化使 $tb=-1-3=-4$，故框架为 $-5$，交形式 $Q=(-5)$。一零手柄一二手柄给 $\chi=2$，唯一交数负给 $\sigma=-1$，边界一阶同调为 $\mathbb Z/5$。

</div>

<div data-mb-solution="ch53-ex03-answer" data-mb-for="ch53-ex03">

**53.3 解。** 由 (53.4)，$Q=\begin{pmatrix}-3&2\\2&-2\end{pmatrix}$，行列式 $6-4=2>0$、迹 $-5<0$，故负定且签名 $-2$。条目最大公因子一，Smith 正规形为 $\operatorname{diag}(1,2)$，故 $H_1(Y)=\mathbb Z/2$。两个二手柄使 $\chi=1+2=3$。

</div>

<div data-mb-solution="ch53-ex04-answer" data-mb-for="ch53-ex04">

**53.4 解。** 矩阵的所有条目最大公因子二，秩为一，因此 Smith 形式为 $\operatorname{diag}(2,0)$（非零因子取正）。由余核得 $H_1(Y)=\mathbb Z/2\oplus\mathbb Z$。存在自由一阶同调，故有理一阶 Betti 数为一，不能称为有理同调三球。

</div>

<div data-mb-solution="ch53-ex05-answer" data-mb-for="ch53-ex05">

**53.5 解。** 长正合列片段 $H_2(X)\to H_2(X,Y)\to H_1(Y)\to H_1(X)$ 中，最后项因仅有零手柄与二手柄而为零。Poincaré–Lefschetz 对偶将中间相对群 $H_2(X,Y)$ 识别为 $H^2(X)$，在绝对二群基及其对偶基中，第一个箭头按定义为交矩阵 $Q$，故 $H_1(Y)$ 是它的余核。$H_1(X)=0$ 仍成立，但并未要求 $Q$ 是幺模矩阵，边界余核通常非零。

</div>

## 第五十四章

<div data-mb-solution="ch54-ex01-answer" data-mb-for="ch54-ex01">

**54.1 解。** $p=6$ 给 $k=4$，旋转值 $-4,-2,0,2,4$。$c_1$ 模六分别为 $2,4,0,2,4$。对应 $d_3=-(1+r^2/6)/4$，故 $r=\pm4$ 为 $-11/12$，$r=\pm2$ 为 $-5/12$，$r=0$ 为 $-1/4$。每对互为相反的非零旋转值具有相同的 $d_3$。

</div>

<div data-mb-solution="ch54-ex02-answer" data-mb-for="ch54-ex02">

**54.2 解。** $Q=(-2)$，$\chi=2,\sigma=-1$，旋转为零所以 $c_1^2=0$。由 (54.4)，$d_3=(0+3-4)/4=-1/4$。标准三球面由标准四球填充，Euler 特征一、签名和 Chern 平方零，因此 $d_3=-1/2$，二者不同；其底层三维流形本来也不同。

</div>

<div data-mb-solution="ch54-ex03-answer" data-mb-for="ch54-ex03">

**54.3 解。** $Q^{-1}=\frac15\begin{pmatrix}-3&-1\\-1&-2\end{pmatrix}$，$r=(0,-1)^T$ 给平方 $-2/5$。$\chi=3,\sigma=-2$，故 $d_3=(-2/5+6-6)/4=-1/10$。将 $r$ 同时取负不改变二次型的值，因而与 $r=(0,1)^T$ 有相同的 $d_3$；但这并不自动证明边界 Spin^c 类相同。

</div>

<div data-mb-solution="ch54-ex04-answer" data-mb-for="ch54-ex04">

**54.4 解。** $-2$ 与 $2$ 在 $\mathbb Z/4$ 中相等；平方比均为 $r^2/p=1$，所以两 $d_3$ 均为 $-(1+1)/4=-1/2$。然而它们的 Spin^c 仿射差 $(r'-r)/2=(2+2)/2=2\not\equiv0\pmod4$，故在固定标记下仍是不同类。这正是行列式 Chern 类无法完全看见二阶挠结构的例子。

</div>

<div data-mb-solution="ch54-ex05-answer" data-mb-for="ch54-ex05">

**54.5 解。** 写 $r=-(p-2)+2j$，其中 $j=0,\ldots,p-2$。相对于 $r_0$ 的仿射差 $(r-r_0)/2=j$，模 $p$ 恰依次得到 $0,1,\ldots,p-2$，显然各不相同。欠缺的剩余类是 $p-1\equiv-1\pmod p$。这描述该稳定化手术族在固定边界标记下的像，并不单凭此结果排除其它接触结构实现剩余的 Spin^c 类。

</div>

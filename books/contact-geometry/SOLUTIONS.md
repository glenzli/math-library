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

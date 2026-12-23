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

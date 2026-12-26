# 练习解答

## 第一章　从叶片拼出环面上的叶

<div data-mb-solution="fhol01-parabolic-plaques-solution" data-mb-for="fhol01-parabolic-plaques">

**1.1　弯曲的叶片。** 取 $u=x$、$v=y-x^2$，逆为 $(u,v)\mapsto(u,v+u^2)$。限制到积盒，叶片即 $v$ 固定的曲线段。点 $(1,3)$ 给 $v=2$，故整片叶为 $y=x^2+2$，在该点切向量方向为 $(1,2)$。若将 $y$ 直接当成横截坐标，固定 $y$ 给水平线段。在任一开曲线段上，$y=x^2+2$ 随 $x$ 变化，所以这套水平叶图无法表示所给曲线族。

</div>

<div data-mb-solution="fhol01-rational-slope-fiber-solution" data-mb-for="fhol01-rational-slope-fiber">

**1.2　斜率 $-2/3$。** 命题 1.3 给出最小正周期 $3$。改变 $x,y$ 的实提升只会使 $3y+2x$ 加上整数。沿叶代入 $(x+t,y-2t/3)$，它保持原值。反过来，若两点的代表 $(x,y),(x',y')$ 满足 $N=3(y'-y)+2(x'-x)\in\mathbb Z$，先取 $t=x'-x+m$，其中 $m\in\mathbb Z$，以使第一坐标相同。第二坐标也相同当且仅当
$$
y'-\bigl(y-2t/3\bigr)=\frac{N+2m}{3}\in\mathbb Z.
$$
因为 $2$ 在模 $3$ 下可逆，总能选这样的 $m$。所以两点在同一片叶上。

</div>

<div data-mb-solution="fhol01-dense-distinct-solution" data-mb-for="fhol01-dense-distinct">

**1.3　两片不同的稠密叶。** 若 $[0,1/2]$ 在过 $[0,0]$ 的叶上，必有整数 $m$ 使 $m\lambda\in 1/2+\mathbb Z$。$m=0$ 时不可能，$m\ne0$ 又会推出 $\lambda$ 有理，故两片叶不同。在任一竖直圆上，两片叶各自的交点集合是整数倍 $m\lambda$ 在第二坐标中的一个平移。命题 1.3 的抽屉论证说明各集合都稠密，因而二者都与给定的任一非空开弧相交。

</div>

<div data-mb-solution="fhol01-variable-plane-field-solution" data-mb-for="fhol01-variable-plane-field">

**1.4　只改一个系数。** 在 $(x_0,y_0,z_0)$ 附近，投影到 $xy$ 平面的微分在给定分布上可逆。任何相切曲面可在该点附近写为 $z=f(x,y)$。比较生成向量得 $f_x=g(y)$、$f_y=0$。对两式分别求 $y$ 和 $x$ 偏导，得到 $g'(y)=0$。由于投影的局部图域包含 $(x_0,y_0)$ 的一个开积盒，$g'$ 在该积盒的 $y$ 区间上恒为零，从而 $g$ 在该区间为常数。反过来，若 $g=C$ 在附近成立，则 $z=z_0+C(x-x_0)$ 的图像通过指定点，其切平面恰为所给分布。

</div>

<div data-mb-solution="fhol01-torus-shear-solution" data-mb-for="fhol01-torus-shear">

**1.5　剪切环面。** 反向映射为 $[X,Y]\mapsto[X-Y,Y]$，它与原映射都由整矩阵诱导，所以给出环面的微分同胚。方向 $(1,\lambda)$ 变成 $(1+\lambda,\lambda)$。若 $\lambda=-1$，新方向为 $(0,-1)$，叶是竖直圆。若 $\lambda\ne-1$，新斜率为 $\lambda/(1+\lambda)$。对实数 $\lambda\ne-1$，它为有理数当且仅当 $\lambda$ 有理，因为反解为 $\lambda=\lambda'/(1-\lambda')$，而此处 $\lambda'=\lambda/(1+\lambda)\ne1$。因此有理与无理的两类行为保持。也可直接用该映射是同胚，知它保持闭合子集与稠密子集的性质。

</div>

## 第二章　把圆上的回位映射变成叶回路

<div data-mb-solution="fhol02-inverse-return-solution" data-mb-for="fhol02-inverse-return">

**2.1　同一回路的两个方向。** 在时刻 $-1$ 与 $-2$，起点 $[0,y]_f$ 分别到达 $[-1,y]_f=[0,f^{-1}(y)]_f$、$[-2,y]_f=[0,f^{-2}(y)]_f$。两个返回映射分别是 $f^{-1}$、$f^{-2}=(f^{-1})^2$。对过 $[0,0]_f$ 的闭叶，负向走一圈用时 $-1$，其返回导数是 $(f^{-1})'(0)=1/f'(0)=1/(1+\varepsilon)$，由逆函数的求导公式得到。

</div>

<div data-mb-solution="fhol02-rational-rotation-solution" data-mb-for="fhol02-rational-rotation">

**2.2　转五次才走完一圈。** 第 $m$ 次正返回的映射是 $x\mapsto x+2m/5$ 模整数。它固定一点当且仅当 $2m$ 是 $5$ 的倍数，最小正整数解为 $m=5$。故每片叶都是周期 $5$ 的闭圆，走一整圈后 $f^5=\mathrm{id}$，返回芽也恒等。第一次回到横截圆只经过时间 $1$，映射为非恒等旋转，原来的横截点还未回到自身。

</div>

<div data-mb-solution="fhol02-flat-derivative-solution" data-mb-for="fhol02-flat-derivative">

**2.3　导数为一的非恒等返回。** 有 $F(x+1)=F(x)+1$，而
$$
F'(x)=1+\varepsilon\sin^2(2\pi x)\cos(2\pi x)\ge1-\varepsilon>0.
$$
$F(x)-x$ 有界，故 $F$ 严格递增且满射，由逆函数定理得到光滑逆，因而 $f$ 为圆周微分同胚。又有 $F(0)=0$、$F'(0)=1$。对充分小的正 $x$，$\sin(2\pi x)>0$，所以 $0<F(x)-x<1$，模整数后仍不是同一点。因此 $f$ 在 $[0]$ 的任何邻域都不恒等。由定理 2.3，这个芽正是对应闭叶的 holonomy，其导数为 $1$。

</div>

<div data-mb-solution="fhol02-reflection-solution" data-mb-for="fhol02-reflection">

**2.4　反射悬挂。** 固定点需满足 $2x\in\mathbb Z$，在圆周上恰为 $[0]$、$[1/2]$，对应周期 $1$ 的叶。在两固定点附近，以相应点为坐标零点，返回为局部反射 $u\mapsto-u$，芽非恒等。对其余点，$f$ 第一次迭代不固定该点，但 $f^2=\mathrm{id}$，故各自对应周期 $2$ 的闭叶，一整圈的返回芽为恒等。

</div>

<div data-mb-solution="fhol02-shifted-transversal-solution" data-mb-for="fhol02-shifted-transversal">

**2.5　把横截圆局部挪动。** 重选圆弧使坐标有效。在 $|t|<1/4$ 的开条带内，新截面是光滑图像 $t=\eta(x)$，其横截坐标为 $x$，所以它横截于沿 $t$ 的叶。沿正向从 $h(x)$ 出发，若在时刻 $s$ 到达 $h(y)$，由商的定义恰有某个整数 $n$ 满足
$$
\eta(x)+s=\eta(y)+n,\qquad y=f^n(x).
$$
对 $n=0$，这只给 $s=0$。对 $n<0$，$s=n+\eta(y)-\eta(x)<0$。充分靠近固定点 $x_0$ 时，$f(x)$ 仍在圆弧内，因此 $n=1$ 确实给出正时刻 $1+\eta(f(x))-\eta(x)$，落在 $(1/2,3/2)$。$n\ge2$ 给出的任何时刻都大于 $3/2$，所以这就是首返。新横截片上的返回为 $h(x)\mapsto h(f(x))$，即在 $h(x_0)$ 的芽 $h\circ f\circ h^{-1}$。

</div>

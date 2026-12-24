# 第四十三章　同一份极小图的面积可以变成对偶最大化问题，边界通量也一并转换

上一章从两个偏微分方程得到极小图与类空极大图之间的局部对偶。本章把这个对应提升到有边界的变分问题：极小面积密度是严格凸函数，它的凸共轭恰好是类空面积密度的负值。由 Fenchel 不等式和散度零的通量，可以把固定边界高度的面积最小化写成一个具有可检验下界的对偶最大化问题；如果光滑极小图已经存在，其通量会使这个界精确达到。最后再对梯度变换求导，看出两份线性化椭圆方程怎样通过旋转后的加权通量互相映射。

## 43.1 凸面积密度的精确共轭函数

在 $\mathbb R^2$ 上令 $F(p)=\sqrt{1+\lvert p\rvert^2}$。凸共轭定义为

$$
F^*(w)=\sup_{p\in\mathbb R^2}(p\cdot w-F(p)).
$$

当 $\lvert w\rvert<1$ 时，驻值要求 $\nabla F(p)=p/\sqrt{1+\lvert p\rvert^2}=w$，唯一解为 $p=w/\sqrt{1-\lvert w\rvert^2}$。严格凸性来自 Hessian

$$
A(p)=\frac{I}{\sqrt{1+\lvert p\rvert^2}}
-\frac{pp^T}{(1+\lvert p\rvert^2)^{3/2}}>0.
\tag{43.1}
$$

因此驻值就是上确界，代入有 $F^*(w)=-\sqrt{1-\lvert w\rvert^2}$。若 $\lvert w\rvert=1$，Cauchy–Schwarz 给 $p\cdot w-F(p)\le\lvert p\rvert-\sqrt{1+\lvert p\rvert^2}<0$；沿 $p=tw$、$t\to+\infty$ 时趋向零，故上确界零但不在有限 $p$ 达到。若 $\lvert w\rvert>1$，沿 $p=tw/\lvert w\rvert$ 令 $t\to+\infty$ 则表达无界。因此

$$
F^*(w)=\begin{cases}
-\sqrt{1-\lvert w\rvert^2},&\lvert w\rvert\le1,\\
+\infty,&\lvert w\rvert>1.
\end{cases}
\tag{43.2}
$$

Fenchel 不等式 $F(p)+F^*(w)\ge p\cdot w$ 对允许的 $w$ 写成

$$
\boxed{\sqrt{1+\lvert p\rvert^2}
\ge p\cdot w+\sqrt{1-\lvert w\rvert^2}\qquad(\lvert w\rvert\le1).}
\tag{43.3}
$$

对有限的 $p$，等号恰在 $w=\nabla F(p)$ 成立。对偶变量的约束 $|w|\le1$ 不是为方便人为增加的，而是凸共轭在单位球外就发散。

## 43.2 从固定边界高度到散度零的对偶场

令 $\Omega$ 为有界连通平面域，边界光滑，$h$ 为指定的光滑边界高度。为使积分和分部积分直接合法，本节取全部函数与向量场至少 $C^1(\overline\Omega)$，有关方程的经典解另取 $C^2$。记原泛函

$$
\mathcal A(u)=\int_\Omega F(\nabla u),\qquad u|_{\partial\Omega}=h .
$$

设 $w$ 是任意 $C^1$ 向量场，满足 $\operatorname{div}w=0$、$|w|\le1$，对 (43.3) 积分并用散度定理：

$$
\begin{aligned}
\mathcal A(u)
&\ge\int_\Omega\sqrt{1-\lvert w\rvert^2}+\int_\Omega\nabla u\cdot w\\
&=\int_\Omega\sqrt{1-\lvert w\rvert^2}
+\int_{\partial\Omega}h\,w\cdot n.
\end{aligned}
\tag{43.4}
$$

右端记 $\mathcal D(w)$，只用指定边界高度与对偶场，不需要知道未知内部的高度。故任何可行对偶场给一个面积下界。特别地，若已有光滑极小图 $u_*$ 满足边界条件，则 $w_*=\nabla F(\nabla u_*)$ 满足 $\operatorname{div}w_*=0$ 与 $|w_*|<1$。由 Fenchel 等号得

$$
\mathcal A(u_*)=\mathcal D(w_*).
$$

因此同时得到两个极值：

$$
\boxed{
\min_{u|_{\partial\Omega}=h}\mathcal A(u)
=\max_{\operatorname{div}w=0,\ |w|\le1}\mathcal D(w)
=\mathcal A(u_*).
}
\tag{43.5}
$$

这里的存在前提是已经有一份具有上述光滑性的极小图 $u_*$；本论证并不单独建立任意边界高度和任意非凸定义域上的解存在性。它证明一旦该解存在，就能用显式对偶场提供严格的极值证书。对于只允许弱解、边界数据不光滑或对偶场只有弱散度的扩展，还需另外确定函数空间与边界迹。

唯一性也可直接得到。如果另一候选高度 $u$ 同样使面积达到 $\mathcal D(w_*)$，则 (43.3) 的逐点非负差积分为零，连续性使其处处为零。因此 $w_*=\nabla F(\nabla u)=\nabla F(\nabla u_*)$，严格凸性使梯度相等，连通性和相同边界值使 $u=u_*$。若另一候选场 $w$ 达同一最大值，用 $u_*$ 积分同样的非负差，得 $w=\nabla F(\nabla u_*)=w_*$。边界处采用连续延拓。这给出原图和最优对偶通量场的唯一性。

## 43.3 在单连通域写成极大图的自然边界问题

若 $\Omega$ 还单连通，任一光滑散度零场 $w$ 可按上一章写成 $w=-J\nabla v$，其中 $J$ 是逆时针九十度旋转。若场光滑到边界且边界光滑，可在域内积分闭形式得到 $v$，并由局部边界邻域的原函数连续延拓至边界；梯度本身已连续延至边界。对偶约束即 $|\nabla v|\le1$。以 $\tau=Jn$ 为边界正向单位切向，则 $(-J\nabla v)\cdot n=\nabla v\cdot Jn=\partial_\tau v$，故

$$
\mathcal D(-J\nabla v)
=\int_\Omega\sqrt{1-\lvert\nabla v\rvert^2}
+\int_{\partial\Omega}h\,\partial_\tau v
=\int_\Omega\sqrt{1-\lvert\nabla v\rvert^2}
-\int_{\partial\Omega}v\,\partial_\tau h.
\tag{43.6}
$$

最后一个等式是在每个闭边界分支上作切向分部积分。$\int_{\partial\Omega}\partial_\tau h=0$，故给 $v$ 加常数不改变对偶泛函。对于严格类空的光滑 $v$（在闭域上 $|\nabla v|<1$），允许任意光滑变分 $\psi$，一阶条件为

$$
-\int_\Omega\frac{\nabla v}{\sqrt{1-\lvert\nabla v\rvert^2}}\cdot\nabla\psi
-\int_{\partial\Omega}\psi\,\partial_\tau h=0.
$$

先用内部支撑 $\psi$ 得极大图方程，再允许任意边界读数并分部积分，得自然边界条件

$$
\boxed{
\operatorname{div}\left(\frac{\nabla v}{S}\right)=0,\qquad
\frac{\nabla v}{S}\cdot n=-\partial_\tau h .
}
\tag{43.7}
$$

这一符号可由对偶梯度关系独立核对：$\nabla v/S=J\nabla u_*$，所以 $(J\nabla u_*)\cdot n=-\nabla u_*\cdot Jn=-\partial_\tau h$。边界原来的 Dirichlet 高度变成了对偶极大图的归一化法向通量，未强迫两份图具有相同高度值。对 (43.6) 的严格类空候选，密度为严格凹函数，边界项线性；因此若有光滑驻值解，就是最大值解（对梯度可达到单位球边界的其他可行候选，可用凸域上的切线支撑不等式比较）。上一节已给出与原极小图存在性相容的最优解与唯一性，$v$ 的唯一性只到一个加常数。

非单连通时，并非每个散度零场都有单值的 $v$（上一章的悬链面通量就是反例）。此时 (43.4)–(43.5) 的向量场对偶仍成立，但如果直接只在单值势空间上最大化 (43.6)，可能不包含所有可行通量；不能不检查周期就声称两种对偶变分的可行空间完全一致。

## 43.4 线性化椭圆算子之间也有旋转对偶

在一份对应的极小图与极大图上，令 $p=\nabla u_*$、$q=\nabla v=Jp/W$，$W=\sqrt{1+\lvert p\rvert^2}$、$S=1/W$。极小方程的线性化为

$$
L_u\varphi=\operatorname{div}\bigl(A(p)\nabla\varphi\bigr),
$$

其中 $A$ 为 (43.1)（对归一化梯度求导即可）。极大图的归一化通量 $\nabla v/S$ 对梯度求导给

$$
B(q)=\frac I S+\frac{qq^T}{S^3},\qquad
L_v\psi=\operatorname{div}\bigl(B(q)\nabla\psi\bigr).
$$

两者都对称正定：在平行于各自梯度及垂直于它的方向上，$A$ 的特征值分别为 $W^{-3},W^{-1}$，$B$ 的为 $S^{-3},S^{-1}$。当梯度为零，两方向的值均为一。若原图在闭域上梯度有统一上界，则 $W$ 有上界、$S$ 有正下界，二者皆一致椭圆。接近极大图的类空边界 $S\downarrow0$ 时，不能保证这些统一常数保持。

再将非线性恒等式 $q=Jp/W$ 与 $q/S=Jp$ 对 $p$ 求导，得到

$$
\boxed{B(q)J A(p)=J.}
\tag{43.8}
$$

因此若 $\varphi$ 是极小方程线性化使 $L_u\varphi=0$ 的 $C^2$ 解，则向量场 $J A(p)\nabla\varphi$ 仍对应闭一形式。在单连通局部域可取势 $\psi$，使 $\nabla\psi=J A(p)\nabla\varphi$。乘 $B$ 后得 $B(q)\nabla\psi=J\nabla\varphi$，其散度零，于是 $L_v\psi=0$。反方向从极大线性化的解 $\psi$ 出发，取 $\nabla\varphi=-J B(q)\nabla\psi$，由散度零得到局部原函数；同一矩阵恒等式保证反演。这个结论只关于图高度坐标的线性化散度方程，不自动等价于无坐标约束的法向 Jacobi 算子形式；后者还需要把高度变分转换为相应法向变分。

## 43.5 一个使边界对偶值完全可算的仿射例子

取有界光滑域 $\Omega$、边界高度 $h(x)=p_0\cdot x+c$，其中 $p_0$ 固定。仿射极小图 $u_*=h$ 在内部同式定义，归一化通量为常向量 $w_*=p_0/W_0$，其中 $W_0=\sqrt{1+\lvert p_0\rvert^2}$。不用预知几何解，只在任意候选面积上应用 (43.4)，有

$$
\begin{aligned}
\mathcal D(w_*)&=\frac{\lvert\Omega\rvert}{W_0}
+\int_{\partial\Omega}(p_0\cdot x+c)\frac{p_0}{W_0}\cdot n\\
&=\frac{\lvert\Omega\rvert}{W_0}
+\lvert\Omega\rvert\frac{\lvert p_0\rvert^2}{W_0}
=\lvert\Omega\rvert W_0 .
\end{aligned}
$$

第二式直接由散度定理，常数边界项的通量为零。这个下界与仿射图的面积精确相等。其对偶势 $v(x)=(Jp_0/W_0)\cdot x$ 验证 (43.7)，提供一份无需解非线性方程即可检查的精确最优证书。

## 习题

<div data-mb-exercise="ch43-ex01">

**练习 43.1。** 对 $p=(0,3)$，求达到 (43.3) 等号的 $w$，实际计算 $p\cdot w+\sqrt{1-|w|^2}$；若取 $w=(0,1)$，右端是否仍能等于左端？

</div>

<div data-mb-exercise="ch43-ex02">

**练习 43.2。** 若域的面积为五、边界高度来自 $u=2x-y$，用常通量算出全局最小面积和对偶极大图的一个梯度。说明改变这个极大图的高度常数是否会影响对偶最优值。

</div>

<div data-mb-exercise="ch43-ex03">

**练习 43.3。** 对单位圆盘上的边界高度 $h(\theta)=\cos\theta$，写出自然边界条件的右端，验证仿射 $u=x$ 的对偶图确实满足该条件。

</div>

<div data-mb-exercise="ch43-ex04">

**练习 43.4。** 在一点取 $p=(a,0)$，将 $A,B,J$ 全部写为显式矩阵，并直接验证 (43.8)。若 $a$ 趋向无穷，$A,B$ 的最小和最大特征值怎样变化？

</div>

<div data-mb-exercise="ch43-ex05">

**练习 43.5。** 在单位圆环 $1<r<2$ 上，取非零常数 $a$ 满足 $|a|<1$，令 $w=(a/r)e_r$。验证 $w$ 是 (43.4) 的可行场，却不能写成 $-J\nabla v$ 的单值势形式。解释这对 (43.5) 与 (43.6) 的区别。

</div>

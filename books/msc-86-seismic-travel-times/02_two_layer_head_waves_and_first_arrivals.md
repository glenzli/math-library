# 第二章　快层中的头波何时可行，何时成为初至

发射点和接收点都在表面时，直走只用上层，绕到底下的快层却可能通过更长的路、更早到达。绕路要先付出下行和上行的时间，也要给界面上的路径留出非负的长度。这两条条件导出两个不同的距离。本章直接优化所有触及界面的路径，再与直达路径比较，从而得到完整的双层初至曲线。

## 2.1　把任意触界路径缩成三段

取水平界面 $z=h>0$，上层慢度 $s_1$，下层慢度 $s_2$，先设 $0<s_2<s_1$。发射点为 $(0,0)$，接收点为 $(X,0)$，$X\ge0$。沿用[第一章](01_layered_fermat_and_snell_slowness.md)的走时泛函与快层界面取值。若路径始终在上层，最短走时就是直达支 $T_{\mathrm d}(X)=s_1X$。

对碰到界面的曲线，记第一次与最后一次的接触点分别为 $(a,h)$、$(b,h)$。首尾路径限于上层，其长度各不小于端点弦长；中间路径的慢度至少为 $s_2$，长度至少为 $|b-a|$。所以走时有下界

$$
s_1\sqrt{h^2+a^2}
+s_2|b-a|
+s_1\sqrt{h^2+(X-b)^2}.
\tag{2.1}
$$

用两条上层斜线段与一条快层界面线段就能达到这个下界。若只使用下层开区间，让中间段下沉 $\epsilon$ 再抬回，可使额外走时趋于零；这里直接按所定义的界面值计算。

令 $u=(a+X-b)/2$。由于 $y\mapsto\sqrt{h^2+y^2}$ 严格凸，在 $u$ 固定时，两条斜段的走时在 $a=X-b=u$ 处最小，而界面距离只依赖 $X-2u$。因此只需最小化

$$
\mathcal T_X(u)=2s_1\sqrt{h^2+u^2}+s_2|X-2u|.
\tag{2.2}
$$

当 $u<0$，这个函数的导数 $2s_1u/\sqrt{h^2+u^2}-2s_2<0$；当 $u>X/2$，其导数 $2s_1u/\sqrt{h^2+u^2}+2s_2>0$。最小值因此落在 $0\le u\le X/2$。

## 2.2　可行距离与初至切换距离

**定理 2.1（双层地表初至）。** 定义

$$
D=\sqrt{s_1^2-s_2^2},\qquad
X_{\mathrm g}=\frac{2hs_2}{D},\qquad
X_{\mathrm c}=\frac{2hD}{s_1-s_2}.
\tag{2.3}
$$

当 $X\ge X_{\mathrm g}$ 时，临界折射路径可以取出一段长度为 $X-X_{\mathrm g}$ 的快层界面路径，称为头波路径（等号处该段退化为零）。它的走时为 $T_{\mathrm h}(X)=s_2X+2hD$。在整个 $X\ge0$ 上，最短走时采用直达支直到 $X_{\mathrm c}$；在 $X_{\mathrm c}$ 两支相等，之后采用头波支。

**证明。** 在 $0<u<X/2$，(2.2) 的导数为 $2(s_1u/\sqrt{h^2+u^2}-s_2)$，它严格递增，零点是 $u_c=hs_2/D$。若 $X<2u_c$，最优触界路径取 $u=X/2$，界面段为零，走时 $2s_1\sqrt{h^2+(X/2)^2}$ 大于 $s_1X$。若 $X\ge2u_c$，最优路径用 $u=u_c$；每条斜段满足 $s_1\sin\theta_c=s_2$，即临界折射。代回 (2.2) 得

$$
T_{\mathrm h}(X)=s_2X+2\bigl(s_1\sqrt{h^2+u_c^2}-s_2u_c\bigr)
=s_2X+2hD.
$$

两支之差 $T_{\mathrm h}-T_{\mathrm d}=2hD-(s_1-s_2)X$ 在 $X_{\mathrm c}$ 变号，并且 $X_{\mathrm c}/X_{\mathrm g}=(s_1+s_2)/s_2>1$。因此可行头波先出现，随后才成为初至。两类曲线已覆盖是否触界的全部情形。$\square$

例如取 $s_1=2,s_2=1,h=1$。可行距离为 $2/\sqrt3$，初至切换在 $2\sqrt3$。当 $X=2$ 时头波可走，但直达走时 $4$ 更小；当 $X=4$ 时头波走时为 $4+2\sqrt3<8$，比直达更早。[University of Washington，Seismic Refraction I](https://uw-geophysics-edu.github.io/ess314/lectures/06_seismic_refraction_I.html)

## 2.3　哪些走时数据能恢复层厚

若理想初至曲线的短距离、长距离两段都可用，它们的斜率分别给 $s_1,s_2$。把长距离直线外推到 $X=0$，截距 $I=2hD$ 给 $h=I/(2D)$。这里的截距来自延长直线；零偏移处的真实初至是 $0$，而头波本身只在 $X\ge X_{\mathrm g}$ 可行。若只知道切换之前的初至，则看到的只是 $s_1X$，层厚和下层慢度通常都无法由这段直线确定。

如果下层反而更慢，即 $s_2\ge s_1$，任何曲线走时都不小于 $s_1$ 乘其欧氏长度，后者至少为 $s_1X$。于是直达支始终是初至，(2.3) 的快层阈值不适用。[第三章](03_turning_rays_and_abel_depth_inversion.md)将用连续变速的返回射线代替这里的单一界面。

## 习题

<div data-mb-exercise="compute-feasible-and-first-arrival-offsets">

**2.1　手算两个不同的距离。** 取 $h=3,s_1=5,s_2=4$。求 $X_{\mathrm g},X_{\mathrm c}$。分别在 $X=6,12,20$ 判断头波是否可行、哪支最早，并求其走时。

</div>

<div data-mb-exercise="two-distinct-kinks-in-travel-time">

**2.2　触界最优支和初至支的导数。** 证明最优触界走时在 $X_{\mathrm g}$ 处左右导数相等。再求初至曲线在 $X_{\mathrm c}$ 处的左右导数，用这些斜率区分两个距离。

</div>

<div data-mb-exercise="recover-layer-depth-from-two-lines">

**2.3　用两条走时直线反求参数。** 在双层快下层模型假设下，已知短距初至支为 $5X$，长距初至支为 $3X+16$。求两个速度、层厚和初至切换距离。

</div>

<div data-mb-exercise="slow-lower-layer-counterexample">

**2.4　把快慢顺序换掉。** 取 $s_1=2,s_2=3,h=1$，证明任意偏移的初至都是 $2X$。再说明为什么上层斜段不能有沿下界面传播所需的水平慢度 $p=s_2$。

</div>

<div data-mb-exercise="short-offset-data-depth-nonuniqueness">

**2.5　只看短距数据时，厚度不一定唯一。** 固定 $s_1=5,s_2=3$，用 $h=2$ 和 $h=3$ 两个模型比较区间 $0\le X\le6$ 上的初至。它们何时开始给出不同的初至？

</div>

[查看习题解答](SOLUTIONS.md#第二章)

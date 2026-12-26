# 习题解答

## 第一章

<div data-mb-solution="mc01-hermitian-examples-solution" data-mb-for="mc01-hermitian-examples">

**1.1　从矩阵上辨认圆块。** 第一只矩阵的系数为 $a=2,b=1+i,d=-1$，所以 $|b|^2-ad=4>0$。配方得到 $|z+(1+i)/2|^2=1$，故圆心为 $-(1+i)/2$、半径为 $1$。因 $a\ne0$，它不含 $\infty$。第二只矩阵的系数为 $a=0,b=i,d=-2$，其有限方程是 $2\operatorname{Re}(-iz)-2=0$，即 $\operatorname{Im}z=1$。因 $a=0$，须加入 $\infty$。第三只矩阵的行列式为零，方程在有限图是 $|z-1|^2=0$，而 $\infty$ 不满足齐次方程，所以零点集仅为 $\{1\}$。

</div>

<div data-mb-solution="mc01-inversion-image-solution" data-mb-for="mc01-inversion-image">

**1.2　取倒数后的边界情况。** 写 $w=x+iy$。对增广直线，有限且非零的像点满足 $\operatorname{Im}(1/w)=-y/(x^2+y^2)=1$，整理得

$$
x^2+(y+1/2)^2=1/4.
$$

补上由原来的 $\infty$ 映来的 $w=0$，便得到整只圆周。原直线没有 $z=0$，故像不含 $\infty$。

对第二只圆，代入得到 $|1-2w|^2=|w|^2$，即 $3|w|^2-4\operatorname{Re}w+1=0$。配方后是 $|w-2/3|=1/3$。原圆同时缺少 $0$ 和 $\infty$，所以像也不含这两点，并且所求有限方程确实在 $w=0$ 不成立。

</div>

<div data-mb-solution="mc01-explicit-normalization-solution" data-mb-for="mc01-explicit-normalization">

**1.3　让单位圆变成实轴。** 欲使 $i$ 成为分母零点、$-i$ 成为分子零点，可以令 $N(z)=c(z+i)/(z-i)$。在 $z=1$ 要取值 $1$，所以 $c=(1-i)/(1+i)=-i$。该分式的分子和分母没有公共零点，表示可逆的 Möbius 变换。直接代入得 $N(-1)=(-i)(-1+i)/(-1-i)=-1$。无穷远点的像可用最高次系数之比计算，为 $-i$。前一个像为实数，后一个为非实数，因此 $-1$ 在通过 $i,-i,1$ 的圆块上，而 $\infty$ 不在。

</div>

<div data-mb-solution="mc01-conjugation-solution" data-mb-for="mc01-conjugation">

**1.4　保关联的复共轭。** 同乘非零代表系数 $\lambda$ 后，共轭代表只同乘 $\overline\lambda$，所以 $J$ 良定义。它固定 $\infty$，在有限图为 $z\mapsto\overline z$，故将圆心 $c$、半径 $r$ 的圆送到圆心 $\overline c$、半径仍为 $r$ 的圆，也将 $a+\mathbb R v$ 送到 $\overline a+\mathbb R\overline v$。因此保圆块。把每个代表替换为其共轭后，每个二阶行列式也取共轭，故交比变为 $\overline{[p,q;r,s]_{\mathbb C}}$。$J$ 固定 $\infty,0,1$，如果它由可逆复矩阵诱导，则命题 1.5 的唯一性要求它为恒等映射。但是 $J(i)=-i$，矛盾。

</div>

<div data-mb-solution="mc01-order-and-cross-ratio-solution" data-mb-for="mc01-order-and-cross-ratio">

**1.5　次序与第四点。** 利用交比不变性把原四点同时送到 $(\infty,0,1,\lambda)$。第一个新次序为 $(0,\infty,1,\lambda)$，代入齐次行列式得到 $\lambda^{-1}$。第二个为 $(\infty,1,0,\lambda)$，得到 $(1-\lambda)/(1-0)=1-\lambda$。

固定原来前三点，归一化变换 $N$ 双射，并把它们分别送到 $\infty,0,1$。因此每个有限且不等于 $0,1$ 的 $\lambda$ 有唯一第四点 $s=N^{-1}(\lambda)$，与前三点都不同。实数 $\lambda\ne0,1$ 填满实轴去掉 $0,1$ 后的部分，把它带回原图即得原圆块去掉 $p,q,r$ 的全体点。

</div>

## 第二章

<div data-mb-solution="mc02-derived-at-zero-solution" data-mb-for="mc02-derived-at-zero">

**2.1　删去原点后的直线。** 两个导出点在 $w$ 图中分别为 $1/2$ 和 $-i$。设 $w=u+iv$，连接它们的直线是 $2u-v=1$。对原图的有限非零点 $z=x+iy$，将 $w=(x-iy)/(x^2+y^2)$ 代入直线方程，得到 $2x+y=x^2+y^2$，即

$$
(x-1)^2+(y-1/2)^2=5/4.
$$

原点对应 $w=\infty$，应作为该圆块的点加入，也正好满足这个圆方程。原图的 $\infty$ 对应 $w=0$，而 $0$ 不在直线 $2u-v=1$ 上，所以不属于原圆块。

</div>

<div data-mb-solution="mc02-chart-change-solution" data-mb-for="mc02-chart-change">

**2.2　两种导出坐标。** 将 $z+i$ 拆成 $(z-1)+(1+i)$，得到 $w_2=1+(1+i)w_1$。这个等式也在原图的 $\infty$ 处成立，因为两坐标分别给出 $w_1=0,w_2=1$。任意两个坐标点的差被乘以 $1+i$，绝对值因此乘以 $\sqrt2$。一条实仿射直线的实方向子空间 $\mathbb R v$ 变成 $\mathbb R(1+i)v$。共同乘以同一非零复数保持两个实方向子空间是否相等，因此平行关系保持。

</div>

<div data-mb-solution="mc02-infinity-tangent-solution" data-mb-for="mc02-infinity-tangent">

**2.3　无穷远处的两种相遇。** 在 $D$ 上先写 $z=t+i$，再用 $s=1/t$，得到 $u_D(s)=s/(1+i s)$。该式延拓到 $s=0$，其导数在零处为 $1$，故与 $C$ 在 $u$ 图下的实方向相同。对 $s\ne0$，虚部为 $-s^2/(1+s^2)<0$，所以两支均在实轴的同一侧。有限图中 $\operatorname{Im}z=1$ 与实轴不交，故 $C\cap D=\{\infty\}$。

在 $E$ 上写 $z=it$，得到 $u_E(s)=-is$。它在零处的切线为虚方向，虚部 $-s$ 在零两侧反号，所以两支穿过实轴。有限图相交于 $z=0$，加上无穷远点，故 $C\cap E=\{0,\infty\}$。

</div>

<div data-mb-solution="mc02-tangent-special-points-solution" data-mb-for="mc02-tangent-special-points">

**2.4　圆外一点为何可能给出直线。** 用 $w=1/(z-1)$，单位圆的有限像为 $\operatorname{Re}w=-1/2$。若 $q=2$，其像是 $1$，故平行线是 $\operatorname{Re}w=1$。把 $w=(x-1-iy)/((x-1)^2+y^2)$ 代入得到 $(x-1)^2+y^2=x-1$。配方并把 $p$ 补回，得到 $|z-3/2|=1/2$。该圆块不含原图的 $\infty$，因为平行线不经过 $w=0$。

若 $q=\infty$，其像是 $w=0$，故平行线为 $\operatorname{Re}w=0$。将有限非切点拉回得到 $x=1$，再加入切点及 $\infty$，所以原圆块是 $\operatorname{Re}z=1$ 的增广直线。若 $q=-1$，它在单位圆上，任何通过 $1$ 和 $-1$ 的圆块都与单位圆有至少两个共同点，无法在 $1$ 与它关联相切。

</div>

<div data-mb-solution="mc02-tangent-pencil-solution" data-mb-for="mc02-tangent-pencil">

**2.5　全部相切圆块怎样排成一族。** 在导出坐标中，$C$ 变为 $\operatorname{Re}w=-1/2$，而本族变为所有竖直的实仿射直线 $\operatorname{Re}w=b$，其中 $b\in\mathbb R$。把 $\infty$ 加到每条直线后再代回原图，统一表达式是

$$
D_b=\{z\in\widehat{\mathbb C}\setminus\{1\}:\operatorname{Re}(1/(z-1))=b\}\cup\{1\}.
$$

在原图的 $\infty$ 处约定分式值为 $0$，这正是所用的齐次变换规定。对有限且不同于 $1$ 的点，等式变成 $x-1=b((x-1)^2+y^2)$。当 $b=0$ 时给增广直线 $\operatorname{Re}z=1$。当 $b\ne0$ 时，配方得圆心 $1+1/(2b)$，半径 $1/(2|b|)$，且 $\infty$ 不在此圆块上。$b=-1/2$ 对应单位圆自身。

对任意 $z\ne1$，它在导出坐标中有唯一有限的 $w$，其唯一归类参数为 $b=\operatorname{Re}w$。因此所有 $D_b\setminus\{1\}$ 覆盖球面去掉 $1$ 的全体，且任意两个不同参数给出互不相交的两个部分。

</div>

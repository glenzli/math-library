# 第三章　两个八元数的子代数与第四次倍增

在八元数中，$i$、$j$、$\ell$ 一起出现时已经能使结合律失败。若只给两个元素，允许反复相乘并作实线性组合，是否也会到达这样的情形？要回答这一点，可先移去实部，再把两个虚方向正交化。它们的积会给出第三个虚方向，恰好补成一份四元数乘法表。

## 3.1 正交虚方向给出四元数乘法

沿用[第一章](01_associators_and_cayley_dickson_doubling.md)的共轭和[第二章](02_octonion_norm_and_alternativity.md)的平方范数 $N$。对八元数定义
$$
\operatorname{Re}x=\frac{t_D(x)}2\in\mathbb R,\qquad
\operatorname{Im}\mathbb O=\{x\in\mathbb O:\bar x=-x\},\qquad
\langle x,y\rangle=\frac{N(x+y)-N(x)-N(y)}2 .
$$
前两项将 $x$ 分成 $\operatorname{Re}(x)1$ 与纯虚部分 $x-\operatorname{Re}(x)1$。后一项是八个实坐标的内积。因实部是单位坐标，$\operatorname{Re}x=\langle x,1\rangle$。

若 $u$ 纯虚，则 $u^2=-N(u)1$，这是第一章二次关系中 $t_D(u)=0$ 的情形。对纯虚的 $u,v$，比较 $(u+v)^2$ 与 $u^2+v^2$ 又得到
$$
uv+vu=-2\langle u,v\rangle\,1 .
$$
此外，平方范数的乘法性及极化给出
$$
\langle ax,ay\rangle=N(a)\langle x,y\rangle,\qquad
\langle xa,ya\rangle=N(a)\langle x,y\rangle .
$$
例如第一式由 $N(a(x+y))=N(a)N(x+y)$ 减去 $N(ax)$ 和 $N(ay)$ 后除以 $2$ 得到，第二式对右乘作同样的计算。

**命题 3.1（由两个正交虚单位得到四元数子代数）。** 若 $u,v\in\operatorname{Im}\mathbb O$ 正交且 $N(u)=N(v)=1$，令 $w=uv$。则 $1,u,v,w$ 是正交归一组，张成一个与 $\mathbb H$ 同构的带单位实子代数。

**证明。** 由 $uv+vu=0$ 和共轭反序，$\bar w=vu=-w$，所以 $w$ 纯虚。平方范数的乘法性给 $N(w)=1$。左、右乘保持内积的等式给
$$
\langle uv,u\rangle=\langle uv,u1\rangle=N(u)\langle v,1\rangle=0,\qquad
\langle uv,v\rangle=\langle uv,1v\rangle=N(v)\langle u,1\rangle=0 .
$$
因此这四个元素正交归一。它们满足 $u^2=v^2=w^2=-1$、$uv=w$、$vu=-w$。由左右交替律，
$$
uw=u(uv)=(u^2)v=-v,\qquad wv=(uv)v=u(v^2)=-u.
$$
由纯虚正交元素的反交换性，又有 $wu=v$、$vw=u$。这就得到完整的四元数基乘法表。线性映射 $1,i,j,k\mapsto 1,u,v,w$ 因而保乘法，且四个像线性无关。它给出到该张成空间的代数同构。

## 3.2 两个元素足以生成哪些子代数

**定理 3.2（两个八元数生成结合子代数）。** 对任意 $x,y\in\mathbb O$，由它们生成的带单位实子代数同构于 $\mathbb R$、$\mathbb C$ 或 $\mathbb H$。三种情况分别对应于 $x,y$ 的纯虚部分所张成实空间的维数 $0,1,2$。

**证明。** 由于子代数含有单位，加入 $x,y$ 与加入二者的纯虚部分生成同一个子代数。若维数为零，只生成实标量。若维数为一，取这条直线上的单位向量 $u$，其平方为 $-1$。此时 $1,u$ 张成封闭的乘法空间，基乘法等同于 $1,\mathrm i$ 的复数乘法，而且 $u$ 可以由非零的纯虚生成元缩放得到，因此此空间就是所求子代数。

若维数为二，给这个实平面作正交归一化，得到单位纯虚向量 $u,v$。它们都是原纯虚生成元的线性组合，所以生成的代数包含 $u,v,uv$。反过来，命题 3.1 给出的四元数子代数包含该实平面和单位，因而包含 $x,y$。两边包含给出所求代数恰是这份四元数副本。

**例题 3.3（改变生成元，保留同一份四元数表）。** 取 $x=2+i+j$、$y=3+i-j$。它们的纯虚部分张成 $\mathbb Ri+\mathbb Rj$，而
$$
i=\frac{(x-2)+(y-3)}2,\qquad
j=\frac{(x-2)-(y-3)}2 .
$$
所以生成的带单位子代数就是第一槽的 $\mathbb H$。若再添入 $\ell$，右乘 $\ell$ 把这个 $\mathbb H$ 的每个元素 $(a,0)$ 送到 $(0,a)$，故整个 $\mathbb O$ 都被生成。此时 $[i,j,\ell]=2k\ell$ 表明三个生成元可越过结合性的边界。

## 3.3 第四次倍增出现零因子

继续用同一有序对公式，令 $S=D(\mathbb O)$，这是十六维的十六元数代数。第一章的命题 1.2 适用于这次倍增，所以 $S$ 仍带有共轭和标量迹 $t_S$，平方范数 $N_S(a,b)=N(a)+N(b)$ 仍是欧氏范数的平方。第二章证明八元数范数可乘时用到了底代数 $\mathbb H$ 的结合性，那些重括号的步骤不能直接用在 $\mathbb O$ 上。

**命题 3.4（第四次倍增不再给出范数除代数）。** 在 $S$ 中取
$$
X=(i,j),\qquad Y=(\ell,-k\ell),
$$
这里四个槽里的元素属于 $\mathbb O$。则 $X,Y$ 非零，$N_S(X)=N_S(Y)=2$，但 $XY=0$。因此 $N_S$ 不可乘，$S$ 也不满足左交替律。

**证明。** 先在 $\mathbb O=D(\mathbb H)$ 中算三个积。共轭给 $\overline{-k\ell}=k\ell$、$\bar\ell=-\ell$。由这一次倍增的乘法，
$$
(k\ell)j=(0,k\bar j)=(0,-kj)=i\ell,\qquad
(-k\ell)i=(0,(-k)\bar i)=(0,ki)=j\ell,\qquad
j\bar\ell=-j\ell .
$$
所以在 $S$ 的乘法中，
$$
XY=\big(i\ell-\overline{-k\ell}\,j,\;(-k\ell)i+j\bar\ell\big)
  =(i\ell-i\ell,\;j\ell-j\ell)=(0,0).
$$
每个槽中的 $i,j,\ell,k\ell$ 都有平方范数 $1$，故两个输入的平方范数均为 $2$，而积为零。又有 $t_S(X)=0$，第一章的二次关系给 $X^2=-2\cdot1$。因此 $X(XY)=0$，但 $(X^2)Y=-2Y\ne0$，左交替律确实失效。

倍增共轭给出 $\bar X=-X$、$\bar Y=-Y$，所以 $YX=\bar Y\bar X=\overline{XY}=0$。取共轭和平方范数给出的 $Z_0=\bar X/N_S(X)=-X/2$。对任意实数 $t$，令 $Z_t=Z_0+tY$。由双线性和 $X^2=-2\cdot 1$，
$$
XZ_t=-\tfrac12X^2+tXY=1,\qquad Z_tX=-\tfrac12X^2+tYX=1 .
$$
因此每个 $Z_t$ 都是 $X$ 的两侧乘法逆元。由于 $Y\ne0$，不同的 $t$ 给出不同的逆元，$Z_0$ 是共轭公式在其中选出的一个。

左乘映射 $L_X\colon S\to S$，$U\mapsto XU$，有非零核元素 $Y$，所以左消去律在这里失效。即使取 $Z_0$，也有 $(Z_0X)Y=Y$，而 $Z_0(XY)=0$。两种括法的差异正是左乘 $Z_0$ 无法消去左因子 $X$ 的原因。

## 习题

[查看本章题解](SOLUTIONS.md#第三章)

<div data-mb-exercise="ch03-ex01">

**练习 3.1（辨认一份不同的四元数副本）。** 取 $x=1+i+\ell$、$y=2+i-\ell$。求它们生成的带单位实子代数，写出正交归一的基和与标准四元数代数的一个具体同构。

</div>

<div data-mb-exercise="ch03-ex02">

**练习 3.2（何时两个八元数交换）。** 对纯虚的 $u,v$ 证明
$$
N(uv-vu)=4\big(N(u)N(v)-\langle u,v\rangle^2\big).
$$
据此证明两个八元数交换当且仅当它们的纯虚部分线性相关，并求 $\mathbb O$ 中与所有元素都交换的元素。

</div>

<div data-mb-exercise="ch03-ex03">

**练习 3.3（逐项给出三个生成元）。** 仅用 $i,j,\ell$ 的乘积和单位，列出 $\mathbb O$ 的八个标准基向量，并给出一个非零结合子。再说明为什么只用 $j,\ell$ 生成的带单位子代数仍结合。

</div>

<div data-mb-exercise="ch03-ex04">

**练习 3.4（交换十六元数零因子的顺序）。** 取命题 3.4 的 $X,Y$，用倍增公式算出 $YX$。再计算 $(X+Y)(X-Y)$，并判断两个新因子是否非零。

</div>

<div data-mb-exercise="ch03-ex05">

**练习 3.5（正定平方范数的一个保留结论）。** 证明 $S$ 中满足 $E^2=E$ 的元素只有 $0,1$。可用第一章的二次关系，把等式改写为 $E$ 与单位之间的一条实线性关系，并分别处理 $E$ 为实标量和 $E$ 与单位线性无关的情形。

</div>

# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 的解答。** 在交换代数中，$(xy)x=x(xy)=x(yx)$，所以柔性律成立。对题中的二维代数，$(u^2)v=v^2=u$，而 $u(uv)=u\cdot0=0$。故 $[u,u,v]=u\ne0$，左交替律失败。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 的解答。** 用 $ik=-j$、$ki=j$、$jk=i$，有
$$
\begin{aligned}
xy&=((1+i)k-j,\;(1+i)+j(-k))=(k-2j,1),\\
yx&=(k(1+i)-(-j),\;jk+(1-i))=(k+2j,1).
\end{aligned}
$$
第一槽之差为 $-4j$，第二槽不变。两式中的共轭分别用到 $\bar1=1$、$\bar k=-k$、$\bar j=-j$ 与 $\overline{1+i}=1-i$。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 的解答。** 写 $M(a,b)=\begin{pmatrix}a&b\\-\bar b&\bar a\end{pmatrix}$。其共轭转置为
$$
M(a,b)^*=\begin{pmatrix}\bar a&-b\\\bar b&a\end{pmatrix}=M(\bar a,-b),
$$
所以它对应倍增代数的共轭。$\det M(a,b)=a\bar a+b\bar b$，是两项复数模平方之和，恰为 $N_{\mathbb H}((a,b))$。由 §1.3 的嵌入保持乘法，矩阵行列式相乘给出四元数的平方范数相乘。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 的解答。** 对 $x=(a,b)$，直接计算得 $\ell x=(-\bar b,\bar a)$，$x\ell=(-b,a)$。两式相等当且仅当 $a=\bar a$、$b=\bar b$，也就是 $a,b$ 都是实标量。所得集合是 $\mathbb R1+\mathbb R\ell$。因 $\ell^2=-1$，在基 $1,\ell$ 上的乘法表与 $\mathbb C$ 完全相同，$a+b\mathrm i\mapsto a+b\ell$ 给出实代数同构。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 的解答。** $t_D(x)=i+\bar i=0$，$N_D(x)=N_{\mathbb H}(i)+N_{\mathbb H}(j)=2$。命题 1.2 给 $x^2=-2\cdot1$。所以 $1,x$ 的张成对乘法封闭，而 $x$ 不是标量，故两者线性无关。以 $x/\sqrt2$ 替换 $x$ 作第二个基向量，它平方为 $-1$。映射 $a+b\mathrm i\mapsto a\cdot1+b x/\sqrt2$ 于是双射且保乘法，故给出与 $\mathbb C$ 的同构，张成的子代数结合。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 的解答。** 倍增公式给
$$
xy=((1+i)-(-i),\;i(1+i)+1)=(1+2i,i).
$$
两个交叉项中的实部分别是 $\operatorname{Re}((1+i)i)=-1$ 和 $\operatorname{Re}(i(1+i))=-1$，故第一槽的交叉项是 $2$，第二槽的是 $-2$。它们各不为零而相加为零。$N(x)=2+1=3$，$N(y)=1+1=2$，而 $N(xy)=5+1=6=N(x)N(y)$。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 的解答。** $x=(1,1)$、$\bar x=(1,-1)$、$N(x)=2$。由左、右乘的逆公式，$u=\bar x i/2=(i/2,i/2)$，而 $v=i\bar x/2=(i/2,-i/2)$。核对得
$$
\begin{aligned}
xu&=(i/2-(-i/2),\ i/2-i/2)=(i,0),\\
vx&=(i/2-(-i/2),\ i/2-i/2)=(i,0).
\end{aligned}
$$
两式虽然给出同一个积，但两个解的第二槽非零且互为相反数，所以 $u\ne v$。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 的解答。** $(CL_xC)(y)=\overline{x\bar y}=y\bar x=R_{\bar x}y$，且 $C^2=I$。对定理 2.2 的两个算子乘积分别在两端复合 $C$，得到
$$
R_{\bar x}R_x=N(x)I,\qquad R_xR_{\bar x}=N(x)I.
$$
若 $x=(i,j)$，有 $\bar x=-x$、$N(x)=2$。代入左右的算子乘积，分别得到 $-L_x^2=2I$ 与 $-R_x^2=2I$，即 $L_x^2=R_x^2=-2I$。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 的解答。** 令 $\langle a,b\rangle=(N(a+b)-N(a)-N(b))/2$。由 $N(uy)=N(u)N(y)=N(y)$ 和 $L_u$ 线性，极化给 $\langle L_u a,L_u b\rangle=\langle a,b\rangle$。因此它等距。由 $L_u^{-1}=L_{\bar u}$ 及 $\bar u=-u$，有
$$
\langle L_u a,b\rangle=\langle a,L_u^{-1}b\rangle=-\langle a,L_u b\rangle .
$$
这正是斜自伴性。取 $u=\ell=(0,1)$，原乘法给 $(0,1)(a,b)=(-\bar b,\bar a)$。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 的解答。** 左交替律给 $L_{x+y}^2=L_{(x+y)^2}$。展开左边为 $L_x^2+L_xL_y+L_yL_x+L_y^2$，右边为 $L_{x^2}+L_{xy+yx}+L_{y^2}$。消去 $x$、$y$ 各自的平方项，得到所求等式。又因 $\ell j=-j\ell$，
$$
L_i L_\ell j=i(-j\ell)=k\ell,\qquad
L_\ell L_i j=\ell k=-k\ell .
$$
两项之和为零，与 $i\ell+\ell i=0$ 一致。而 $L_{i\ell}j=(i\ell)j=(0,i\bar j)=-k\ell$，所以 $L_iL_\ell j$ 与 $(i\ell)j$ 的值不同。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 的解答。** 去除实部后，两个生成元分别为 $i+\ell$ 与 $i-\ell$。对它们取半和、半差，得 $i,\ell$。两者都是单位纯虚向量，并且分别在倍增的不同槽，故正交。由命题 3.1，所求基为 $1,i,\ell,i\ell$，规定标准 $\mathbb H$ 的 $1,i,j,k$ 分别送到这四个元素，即得到同构。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 的解答。** 因 $u,v$ 纯虚，$\overline{uv}=vu$，且 $uv+vu=-2\langle u,v\rangle 1$。故 $uv$ 的实部为 $-\langle u,v\rangle$，它的纯虚部分正是 $(uv-vu)/2$。实部与纯虚部正交，用范数可乘性可得
$$
N(uv-vu)=4\big(N(uv)-\langle u,v\rangle^2\big)
        =4\big(N(u)N(v)-\langle u,v\rangle^2\big).
$$
若 $u=0$，交换与线性相关都成立。若 $u\ne0$，括号内的差等于 $N(u)N(v-\langle u,v\rangle u/N(u))$，所以它为零恰当且仅当 $v$ 是 $u$ 的实数倍。减去实部不改变两个元素的交换子，因此判据对任意八元数成立。实标量与每个元素都交换。若一个元素的纯虚部分非零，可以在七维纯虚空间取一个与它线性无关的纯虚元素，二者不交换。所以与所有元素都交换的元素恰为实标量。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 的解答。** $ij=k$，所以 $i,j$ 连同单位给出第一槽的四个基向量 $1,i,j,k$。把它们分别右乘 $\ell$，得到第二槽的 $\ell,i\ell,j\ell,k\ell$。这八个向量是有序对空间的标准基，故三个元素生成全部八元数。由例题 1.3，结合子 $[i,j,\ell]=2k\ell\ne0$。若只取 $j,\ell$，两者是相互正交的单位纯虚元素，命题 3.1 给出由 $1,j,\ell,j\ell$ 构成的四元数子代数，因此这两个元素生成的代数结合。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 的解答。** 倍增公式给
$$
YX=\big(\ell i-\bar j(-k\ell),\;j\ell+(-k\ell)\bar i\big).
$$
在 $\mathbb O$ 中，$\ell i=-i\ell$，而 $\bar j(-k\ell)=j(k\ell)=(0,kj)=-i\ell$。又有 $(-k\ell)\bar i=(-k\ell)(-i)=-j\ell$。两槽都为零，所以 $YX=0$。$X,Y$ 的迹都为零且平方范数均为 $2$，故 $X^2=Y^2=-2\cdot1$。展开得
$$
(X+Y)(X-Y)=X^2-XY+YX-Y^2=0 .
$$
两个新因子的第一槽分别为 $i+\ell$ 与 $i-\ell$，都不为零，所以得到另一对非零零因子。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 的解答。** $E^2=E$ 和标量二次关系给 $(t_S(E)-1)E=N_S(E)1$。若 $E$ 与 $1$ 线性无关，则两个系数都必须为零，特别地 $N_S(E)=0$。平方范数正定，所以这将推出 $E=0$，与线性无关矛盾。因此 $E$ 是实标量倍的单位。写 $E=\lambda1$，有 $\lambda^2=\lambda$，故 $\lambda=0$ 或 $1$。两者都确为幂等元。

</div>

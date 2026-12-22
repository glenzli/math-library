# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解。** 记 $L=G^{-1}((1,0))$。在 $L$ 上，$x^2+y^2=1$ 且 $z=x$。导数矩阵为
$$
DG(x,y,z)=
\begin{pmatrix}
2x&2y&0\\
-1&0&1
\end{pmatrix}.
$$
第一行因 $x^2+y^2=1$ 而非零，第二行的第三分量是 $1$，所以两行线性无关。由定义 1.7，$(1,0)$ 是正则值；定理 1.10 给出 $\dim L=1$。

在 $p$ 处，选 $x,z$ 两列所得子矩阵的行列式为 $2$，所以这两个变量可作为定理 1.3 中待解的变量。具体地，在 $x>0$、$|y|<1/2$ 的邻域内，水平集恰由
$$
(x,y,z)=\bigl(\sqrt{1-y^2},y,\sqrt{1-y^2}\bigr),\qquad |y|<1/2
$$
给出。按定理 1.10，在环境空间中识别 $T_pL$ 为 $\ker DG(p)$。核的方程是 $2v_x=0$、$-v_x+v_z=0$，所以 $T_pL=\{(0,s,0):s\in\mathbb R\}$。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解。** $g'(t)=3t^2-3$，因此只有 $t=1,-1$ 是临界点。它们的像分别为 $-2,2$。对任意不等于这两个数的值，所有原像点的导数都非零；而这两个值各有临界点作原像。因此按定义 1.7，正则值恰为 $\mathbb R\setminus\{-2,2\}$。

由 $g(t)-2=(t-2)(t+1)^2$，有 $g^{-1}(2)=\{-1,2\}$。其中 $g'(-1)=0$，所以 $-1$ 是临界点；$g'(2)=9$，所以 $2$ 是正则点。只检查后一个原像点，不足以判定值 $2$ 正则。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解。** 令 $Q(u)=\|u\|^2$，其中 $u\in\mathbb R^2$。在 $q\in S^1$ 处，$dQ_q(v)=2q\cdot v$ 非零。因此 $1$ 是 $Q$ 的正则值。由定理 1.10，$S^1$ 是一维嵌入子流形，其切空间在环境坐标中是 $T_qS^1=\{w:q\cdot w=0\}$。

公式 $p\mapsto p/\|p\|$ 作为到 $\mathbb R^2$ 的映射是光滑的，且像落在 $S^1$，故作为到子空间 $S^1$ 的映射是连续的。要核实光滑性，取 $P(p)$ 附近的切片图 $\Phi$。按命题 1.9，圆上的坐标是 $\Phi$ 的第一分量，所以在 $p$ 附近，$P$ 的坐标表达是 $\pi_1\circ\Phi\circ P$，其中复合时把 $P$ 视为到 $\mathbb R^2$ 的映射。这三个欧氏映射光滑，故 $P$ 光滑。

记 $r=\|p\|$、$q=P(p)$。长度函数沿 $v$ 的导数为 $q\cdot v$。对 $P(p)=p/r$ 求导，在上述环境坐标中得到
$$
dP_p(v)=\frac{v}{r}-\frac{p}{r^2}(q\cdot v)
       =\frac{v-(q\cdot v)q}{r}.
$$
对任意 $w\in T_qS^1$，取 $v=rw$，即有 $dP_p(v)=w$，所以每个 $dP_p$ 都满射。每个 $q\in S^1$ 都是正则值，水平集为 $\{tq:t>0\}$；它是去掉端点的射线，按定理 1.10 是一维的。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解。** 设 $q$ 是正则值，$L=f^{-1}(q)$。若 $L$ 为空，结论成立。否则，因 $M,N$ 同维，定理 1.10 说明 $L$ 是零维嵌入子流形。定义 1.8 中的切片此时只有一个点，故 $L$ 的每个单点集在 $L$ 中都是开集。

另一方面，$N$ 是豪斯多夫空间，$\{q\}$ 闭，故由 $f$ 连续可知 $L$ 在 $M$ 中闭。于是 $L$ 紧：把 $L$ 的任一子空间开覆盖写成 $M$ 中开集与 $L$ 的交，再添上 $M\setminus L$，即可用 $M$ 的紧性抽出有限子覆盖。特别地，用 $L$ 中所有的单点开集作覆盖，有限子覆盖只能在 $L$ 有限时存在。

取不紧的 $M=\mathbb R$，令 $f:\mathbb R\to\mathbb R$ 为 $f(t)=\sin t$。它的零点为 $k\pi$，其中 $k\in\mathbb Z$，而 $f'(k\pi)=(-1)^k\ne0$。所以 $0$ 是正则值，其原像是无限集。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解。** 令 $F(x,y)=y^2-x^3$，则 $\nabla F=(-3x^2,2y)$ 只在原点为零。把 $F$ 限制到开集 $\mathbb R^2\setminus\{(0,0)\}$ 后，$0$ 是正则值。由定理 1.10，$C$ 在每个非原点附近都是一维嵌入子流形。

设 $\gamma(t)=(x(t),y(t))$ 是一条留在 $C$ 中的光滑曲线，在双侧开区间上定义，且 $\gamma(0)=(0,0)$。由于 $y(t)^2=x(t)^3$，有 $x(t)\ge0$。因此 $x$ 在 $0$ 处取极小值，$x'(0)=0$。又因为 $x(0)=0$，有 $x(t)/|t|\to0$，从而
$$
\frac{|y(t)|}{|t|}
=\frac{x(t)^{3/2}}{|t|}
=\left(\frac{x(t)}{|t|}\right)^{3/2}|t|^{1/2}\longrightarrow 0.
$$
所以 $y'(0)=0$，这样的曲线在原点的速度只能为零。

如果 $C$ 在原点附近是一维嵌入子流形，按定义 1.8 可取切片图 $\Phi$，设 $\Phi(0,0)=(u_0,0)$。对充分小的 $|t|$，曲线 $t\mapsto\Phi^{-1}(u_0+t,0)$ 留在 $C$ 中，并经过原点。它在 $0$ 处的速度为 $D\Phi^{-1}(u_0,0)(1,0)$。这个速度非零，因为坐标变换的导数可逆。这和上面的结论矛盾。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解。** 令 $(a,b)=(x,e^xy+x^2)$，其逆是 $x=a$、$y=e^{-a}(b-a^2)$，均为光滑函数，故这是全局坐标变换。原映射在这些变量中为 $(a,b,e^{-a}(b-a^2)+a)$，前两行的微分已满列秩。将目标坐标 $(s,t,w)$ 的最后一项换成 $w-e^{-s}(t-s^2)-s$，保持前两项不变，即得 $(a,b,0)$；再平移前两项可把指定点作为坐标原点。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解。** 对任意 $q\in f(O)$ 取 $p\in O$ 满足 $f(p)=q$。由定理 2.1，在 $O$ 内取小的开坐标乘积 $A\times B$ 包含 $p$，其中映射为 $(a,b)\mapsto a$。这里 $B$ 非空，故该小邻域的像是对应于 $A$ 的目标开邻域，含 $q$ 且包含于 $f(O)$。每个 $q$ 都有这样的邻域，故 $f(O)$ 开。对 $f:\mathbb R^2\to\mathbb R$，$f(x,y)=e^x$，微分 $(u,v)\mapsto e^xu$ 满射，但像只有 $(0,\infty)$。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解。** 因立方函数严格递增，第二分量本身就可区分任意两个参数。导数为 $(2t,3t^2)$，在 $t=0$ 处秩为零，其余点秩为一。所以只有在 $0$ 处不能使用定理 2.1；任意邻域内既有秩零点也有秩一点。单射性没有给出微分单射性。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解。** 前两分量是单位圆到平面的包含，故 $f$ 单射；其微分在切向量上也保留这两个分量，故单射。$S^1$ 闭且有界，故紧，命题 2.4 给出光滑嵌入。按第一章正则水平集定理，在 $(1,0)$ 处的切向量为 $(0,s)$。第三分量的微分为 $2x\,dx-2y\,dy$，在这个切向量上为零，因此像在 $f(1,0)$ 处的切空间为 $\{(0,s,0):s\in\mathbb R\}$。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解。** 对 $p\in F^{-1}(q)$，用定理 2.1 取中心为 $p,q$ 的图。此时 $F(a,b)=(a,0)$，因此原像在图中正是 $a=0$ 的切片，重排变量便得到第一章定义 1.8 的形式。切片的切向量是 $(0,\beta)$，恰是该正规形的微分核，经坐标变换拉回可得 $T_pF^{-1}(q)=\ker dF_p$，其中左边通过包含微分识别为环境切空间的子空间。非空假设只用于选取原像点。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解。** 竖直轴的原像是 $x=0$。在 $p=(0,y)$ 处，微分为 $(a,b)\mapsto(a,2yb)$，其像含水平向量 $(1,0)$；加上竖直轴的切空间便张成整个平面。故横截，包括 $y=0$ 处微分秩仅为一的情形。由定理 3.2，切空间由 $a=0$ 确定，和竖直轴作为直线的切空间相同。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解。** 水平轴的原像为 $y^2=0$，即 $y=0$。在这个原像的每一点，微分的像是水平轴，与目标子流形的切空间相同，故不横截。由于原像本身是水平直线，其切空间只有 $(a,0)$；但是 $df_{(x,0)}(a,b)=(a,0)$ 对所有 $(a,b)$ 均落在目标轴的切方向中，故定理右边的条件在这里会错误地给出整个 $\mathbb R^2$。缺失的是横截性，不是原像的光滑性。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解。** 若 $d=0$，两个球面相同，交集是整个球面，两个切平面的和仍只有二维，故不横截。若 $d>0$，两条单位球面方程相减得到 $x=d/2$，交集满足 $y^2+z^2=1-d^2/4$。当 $0<d<2$ 时，这是一条圆。两个法向量是 $(d/2,y,z)$ 与 $(-d/2,y,z)$；因 $(y,z)\ne(0,0)$，两法向量不平行，故两个切平面横截。$d=2$ 时交集只有 $(1,0,0)$，两法向量平行、不横截。$d>2$ 时无交点，横截条件真空成立。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解。** 纤维积满足 $x^2+y^2=t^3$，故 $t\ge0$，且 $t=0$ 只在 $(0,0,0)$ 发生。微分 $df_{(x,y)}$ 和 $dg_t$ 分别为 $(u,v)\mapsto2xu+2yv$ 和 $w\mapsto3t^2w$；两者同时为零仅在原点，所以式 (3.1) 只在这一点失败。删去源因子的 $t=0$，即将 $P$ 限制到 $(0,\infty)$，便可在整个剩余纤维积上使用命题 3.4。其维数为 $2+1-1=2$，切空间为 $\{(u,v,w):2xu+2yv=3t^2w\}$。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解。** 把 $S$ 的切片图与 $\Psi^{-1}$ 复合，得到 $\Psi(S)$ 的切片图。由链式法则，$d\Psi_q$ 是可逆线性映射，且把 $T_qS$ 送到 $T_{\Psi(q)}\Psi(S)$。故在每个 $q=f(p)\in S$ 处，空间和 $df_p(T_pM)+T_qS$ 为 $T_qN$，当且仅当它经 $d\Psi_q$ 变换后为 $T_{\Psi(q)}N'$。这就是两个横截条件的等价。由于 $\Psi$ 单射，$(\Psi\circ f)^{-1}(\Psi(S))=f^{-1}(S)$，并且两者都用同一个源流形 $M$ 的子空间拓扑。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解。** Jacobian 为
$$
Df(x,y)=\begin{pmatrix}1&0\\y&3y^2+x\end{pmatrix}.
$$
故临界点恰是 $(x,y)=(-3s^2,s)$，$s\in\mathbb R$。其像为 $(u,v)=(-3s^2,-2s^3)$，满足 $u\le0$、$27v^2=-4u^3$。反过来，若这两个条件成立，取唯一实数 $s$ 使 $s^3=-v/2$；由方程得到 $(-u/3)^3=s^6$，因而 $u=-3s^2$，所以隐式方程没有增加额外点。

当 $s\ne0$ 时，目标点 $(-3s^2,-2s^3)$ 除了临界原像 $(-3s^2,s)$，还有正则原像 $(-3s^2,-2s)$。事实上第二分量的方程等价于 $(y-s)^2(y+2s)=0$，而第二个原像的行列式为 $3(4s^2)-3s^2=9s^2\ne0$。因此即使检查到一个满秩原像，也不能排除同一值还有另一个退化原像。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解。** 写 $x=(a,b)\in S^m$，其中 $a\in\mathbb R^k$、$b\in\mathbb R^{m+1-k}$。球面切空间由 $a\cdot u+b\cdot v=0$ 给出，而 $dp_x(u,v)=u$。若 $b\ne0$，给定任意 $u$，取 $v=-(a\cdot u)b/\|b\|^2$ 即满足切空间约束，所以微分满射。若 $b=0$，则 $\|a\|=1$，微分的像为 $a^\perp$，不是整个 $\mathbb R^k$。因此临界值集合是 $\{a:\|a\|=1\}$（$k=1$ 时只有两点）。对 $\|a\|<1$，纤维是所有 $(a,b)$ 满足 $\|b\|=\sqrt{1-\|a\|^2}$，通过沿 $b$ 坐标除以这个正半径，得到与 $S^{m-k}$ 的微分同胚，其逆为乘同一半径并添上坐标 $a$。若 $\|a\|>1$，纤维为空，按定义仍是正则值。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解。** 微分的满秩条件可由某个最大阶子式非零表示，因而是开条件；临界点集合 $C(f)$ 闭。源紧时 $C(f)$ 紧，连续像 $f(C(f))$ 在 Hausdorff 目标中紧且闭，它的补集就是开正则值集合。

把有理数枚举为 $q_1,q_2,\ldots$，取 $U=\bigcup_{j\ge1}(j,j+\tfrac12)$，在第 $j$ 个区间上令 $f(x)=q_j$。因为每个点都有完全落在该区间内的邻域，$f$ 是 $U$ 上的光滑函数。导数处处为零，临界值集合恰好为 $\mathbb Q$。此时正则值集合是无理数集；任何非空开区间都含有有理数，故它不是开集。它仍然稠密，符合 Sard 定理。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解。** 总映射对 $b,y$ 的导数分别为 $(1,0)$ 与 $(2y,1)$，二者张成目标平面，故 $F$ 处处浸没，特别横截 $S$。总原像为
$$
Z=\{(x,0,-x^2): x\in\mathbb R\}.
$$
用 $x$ 作为坐标后，$\pi(x)=-x^2$，导数仅在 $x=0$ 为零，坏参数是 $b=0$。另一方面，切片原像要求 $y=0$、$x^2=-b$。若 $b>0$ 则无解，横截条件自动成立；若 $b<0$ 则有两个解，且切片的 Jacobian 行列式为 $2x$，在两点皆非零；若 $b=0$，唯一原像 $x=y=0$ 处行列式为零，故不横截。两种判别给出同一例外集。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解。** 令 $F:(M\times L)\times\mathbb R^n\to\mathbb R^n$ 为 $F((x,y),a)=f(x)-g(y)-a$。参数微分为 $-I$，故 $F$ 横截零点。定理 4.3 得几乎所有 $a$ 的切片 $F_a$ 也横截零点。这些参数的所求集合正是 $F_a^{-1}(0)$；若非空，由正则水平集定理，它有维数 $m+\ell-n$，其切空间由 $df_x(u)=dg_y(v)$ 给出。若 $m+\ell<n$，任意从 $T_xM\oplus T_yL$ 到 $\mathbb R^n$ 的线性映射都不可能满射，因此正则零纤维只能为空。也就是说，几乎每个平移都能使两个像互不相交。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解。** 对每个 $y\in S^n$，唯一原像是 $x=-y$，微分是切空间上的 $-I$，是同构。设 $(v_1,\ldots,v_n)$ 是 $T_xS^n$ 的正向基，则 $(x,v_1,\ldots,v_n)$ 是 $\mathbb R^{n+1}$ 的正向基，因为外法向 $x$ 放在第一位。用于比较 $a$ 在 $x$ 的定向符号的环境基为 $(-x,-v_1,\ldots,-v_n)$；这组基的符号是 $(-1)^{n+1}$，因而 $\deg a=(-1)^{n+1}$。模 $2$ 度为 $1$。当 $n$ 为偶数，整数度为 $-1$，而恒等映射的度为 $+1$，由定理 5.5 不可能光滑同伦。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解。** 取正则值 $y$。$\sigma$ 因 $f\circ\sigma=f$ 而双射地将 $f^{-1}(y)$ 送到自身。在 $x$ 处求导，有 $df_{\sigma(x)}\circ d\sigma_x=df_x$，于是 $\varepsilon_f(\sigma(x))\cdot(-1)=\varepsilon_f(x)$。故 $\sigma$ 把正号原像与负号原像双射对应，带符号和为零。由定理 5.5，$\deg f=0$。不需要假定 $\sigma$ 是对合，也不要求源 $M$ 连通。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解。** $F_0(x)=x$，所以 $0$ 有一个原像 $0$，微分为正，整数计数和模 $2$ 计数都是 $1$。$F_1$ 恒为 $-1$，$0$ 不在像中，仍为正则值，但计数是 $0$。不满足的是源紧性；这里两端的有限计数不能因此当作定理 5.5 的映射度。在 $0\le t<1$ 时，零纤维唯一的解为 $x=t/(1-t)$，随 $t$ 趋向 $1$ 而趋向 $+\infty$。因此同伦的零原像曲线不紧，不能应用引理 5.2 对两端计数。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解。** 对 $(\theta,\phi)$ 的任一个角度加 $2\pi$ 的整数倍，由于矩阵条目是整数，输出的两个角度也各加 $2\pi$ 的整数倍，故映射在环面上良定义。它在各角度图的微分是矩阵 $\begin{pmatrix}2&1\\1&2\end{pmatrix}$，行列式为 $3$，因而处处可逆并保定向。原像条件为
$$
2\theta+\phi\equiv0,\qquad \theta+2\phi\equiv0\pmod{2\pi}.
$$
第一式给出 $\phi\equiv-2\theta$，代入第二式得到 $3\theta\equiv0$。所以解恰为 $(0,0)$、$(2\pi/3,2\pi/3)$ 和 $(4\pi/3,4\pi/3)$（均按 $2\pi$ 取模）。三点的符号都是 $+1$，整数度为 $3$，模 $2$ 度为 $1$。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 解。** 对 $(t,x)\in[0,1]\times S^n$，设 $H(t,x)=G(tx)$。因为 $\|tx\|\le1$，映射良定义；内点用通常的链式法则，$t=1$ 用 $G$ 的局部延拓，得到所需的光滑性。两端为常值 $G(0)$ 和 $f$。选一个不同于 $G(0)$ 的球面点，常值映射在该正则值的原像为空，故其度为零。由同伦不变性，$\deg f=0$。特别地，恒等映射的度为 $1$，所以它没有这种光滑延拓。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 解。** 若 $\Phi:E\to B\times\mathbb R^r$ 是平凡化，则 $s_j(b)=\Phi^{-1}(b,e_j)$ 是光滑截面并逐点成基。反之，给定这样的 $s_1,\ldots,s_r$，定义 $\Psi(b,a)=\sum_{j=1}^r a_j s_j(b)$。每根纤维上它按一组基取线性组合，故逐纤维双射。在任一局部平凡化中，$\Psi$ 写为 $(b,a)\mapsto(b,A(b)a)$，其中第 $j$ 列为 $s_j(b)$ 的局部坐标。$A(b)$ 是光滑可逆矩阵，所以 $\Psi$ 及其逆 $(b,v)\mapsto(b,A(b)^{-1}v)$ 都光滑；$\Psi^{-1}$ 就是给定标架导出的全局平凡化。秩为零时标架为空、每根纤维只有零向量，相同结论成立。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解。** 用旋转矩阵
$$
A(\theta)=\begin{pmatrix}
\cos(\theta/2)&-\sin(\theta/2)\\
\sin(\theta/2)&\cos(\theta/2)
\end{pmatrix}.
$$
两列都是光滑向量函数，且 $A(\theta+2\pi)=-A(\theta)$，恰与直和丛的识别 $(\theta,v)\sim(\theta+2\pi,-v)$ 相容。所以每列都给出一个良定义的全局光滑截面。$\det A(\theta)=1$，两截面逐点成基，按练习 6.1 可得平凡性。这不意味着单独一份 $L$ 也平凡：两列各有两个分量，用的是可以连续旋转的二维纤维。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解。** 若 $b\ne0$，乘以 $b$ 是同构，故核为 $\{0\}$、像为 $\mathbb R$；若 $b=0$，核为 $\mathbb R$、像为 $\{0\}$。两族子空间在 $0$ 的任何邻域内维数都变化，而局部标架中的子丛纤维维数固定，故二者都不是全底空间上的子丛。限制到开集 $\mathbb R\setminus\{0\}$ 后，核是零丛，像是原平凡线丛。这个例子中每根核与像都存在，缺失的是局部丛结构，不是逐点线性代数本身。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 解。** 对 $p=(x,y,0)\in C$，切空间由 $(-y,x,0)$ 张成。向量 $p$ 与 $e_3=(0,0,1)$ 均与它垂直，且两者都是单位向量并彼此垂直，故它们是一组光滑全局标架。若环境换成 $S^2$，环境切空间是 $p^\perp$；$p$ 不是环境切向量，不能作为法丛元素。$e_3$ 仍和 $p$ 垂直，并和圆周切向量垂直，因此恰好张成 $T_pC$ 在 $T_pS^2$ 中的正交补。所得到的法丛是秩一，而不是秩二。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 解。** 在 $S$ 上有 $s^2+t^2=1$、$z=s$。两梯度 $a=(2s,2t,0)$、$b=(-1,0,1)$ 线性无关：$a\ne0$ 且第三坐标为零，$b$ 的第三坐标为 $1$。故 $DF=\begin{pmatrix}2s&2t&0\\-1&0&1\end{pmatrix}$ 满秩，$S$ 是一维光滑水平集。$T_pS=\ker DF_p$，所以 $a,b$ 皆与切空间垂直，并且以两根独立的向量张成二维法空间。它们光滑地随 $p$ 变化，给出所求标架。

按式 (6.3) 用矩阵 $(DF_p)^{\mathsf T}$ 作法空间的标架列，得正交投影
$$
P^\perp_p=(DF_p)^{\mathsf T}
\begin{pmatrix}4&-2s\\-2s&2\end{pmatrix}^{-1}DF_p .
$$
括号中的 Gram 矩阵行列式是 $8-4s^2\ge4$，因而在整条曲线上可逆。该投影把两个梯度各自保持不变，并把 $\ker DF_p$ 置为零，与所求直和分解一致。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解。** 竖直法段的并为 $[-1,1]\times(-\varepsilon,\varepsilon)$，包含端点的竖边，因而在平面中不是开邻域。对 $y=(x,z)$，到 $(q,0)\in S$ 的距离平方为 $(x-q)^2+z^2$，最小化得到
$$
\pi(x,z)=\bigl(\max\{-1,\min\{1,x\}\},0\bigr).
$$
当 $x$ 从 $1$ 左边经过 $1$ 时，投影的第一分量对 $x$ 的导数从 $1$ 变为 $0$；$x=-1$ 处也不光滑。具体看 $(1+h,0)$（$h>0$）的最近点为右端点 $(1,0)$，差向量 $(h,0)$ 为水平，而不是法向量。定理 7.2 的式 (7.3) 在边界端点只可沿留在 $S$ 内的一侧检验最小值，不能得出对整根切线正交。此例说明不仅法段的像未必开，最近点的光滑性也未必能保留。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解。** 在半径 $a\in\{r,R\}$ 的圆周上，用单位径向量 $p/a$ 表示法向量 $v=t\,p/a$，则 $\Phi(p,v)=(a+t)p/a$。若 $\varepsilon\le r$，允许的 $|t|<\varepsilon$ 使两条圆周的 $a+t>0$；从输出的极径与单位方向唯一且光滑地恢复 $t$ 与 $p$。两像分别是极径区间 $(r-\varepsilon,r+\varepsilon)$ 与 $(R-\varepsilon,R+\varepsilon)$ 对应的开环域；当 $\varepsilon\le (R-r)/2$ 时，这两个开区间不相交，故两个局部逆组成全局逆。若 $\varepsilon>r$，内圆周上可取 $t=-r$，所有点的像都是原点。若 $\varepsilon>(R-r)/2$，沿同一方向，从两圆周分别向外和向内移动 $(R-r)/2$，得到同一个输出。因此最大统一半径为 $\min\{r,(R-r)/2\}$，由于纤维取开区间，恰取等号也有效。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解。** 对式 (7.5) 在 $p$ 处求导，由命题 7.4，若 $P_p$ 表示到 $T_pS$ 的正交投影，则
$$
\operatorname{Hess}\delta(p)=2(I-d\pi_p)=2(I-P_p).
$$
正交直和 $\mathbb R^d=T_pS\oplus (T_pS)^\perp$ 上，这个算子在前一项为零、后一项为 $2I$。因此其秩为 $d-m$，核为 $T_pS$，全部非零特征值都是 $2$（重数 $d-m$）。距离平方的二阶项在法方向非退化，在切方向消失。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解。** 取 $0<a<b<\eta$，取光滑 $\chi:\mathbb R\to[0,1]$，使 $\chi(s)=1$ 在 $s\le a^2$ 成立、$\chi(s)=0$ 在 $s\ge b^2$ 成立。将切向量场通过环境包含视作光滑映射 $X:S\to\mathbb R^d$，并令
$$
\widetilde X(y)=
\begin{cases}
\chi(\delta(y))\,X(\pi(y)),&y\in W_\varepsilon,\\
0,&y\notin W_\varepsilon.
\end{cases}
$$
第一式在管状邻域内光滑。距离函数连续（由三角不等式有 $|\operatorname{dist}(y,S)-\operatorname{dist}(z,S)|\le\|y-z\|$），且邻域外每点的距离至少为 $\varepsilon>b$。因此在每个邻域外点的一小片开邻域中，两式都给出零场，拼接光滑。对 $p\in S$，有 $\chi(\delta(p))=1$ 且 $\pi(p)=p$，故延拓正确。支撑包含于闭集 $\{\operatorname{dist}(\cdot,S)\le b\}$，后者由 $S$ 紧及最近点存在可知有界，在 $\mathbb R^d$ 中紧；并且 $b<\eta$ 给出所需的支撑范围。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解。** 记 $e_\rho=(\cos\theta,\sin\theta,0)$、$e_\theta=(-\sin\theta,\cos\theta,0)$、$e_z=(0,0,1)$。切向量为
$$
\partial_\theta p=(R+r\cos\phi)e_\theta,\qquad
\partial_\phi p=r(-\sin\phi\,e_\rho+\cos\phi\,e_z).
$$
因 $R>r>0$，它们处处非零且正交，所以 $n=\cos\phi\,e_\rho+\sin\phi\,e_z$ 是光滑全局单位法向量。参数化在角度环面上单射：从前两坐标恢复单位方向 $e_\rho$，再用 $(\sqrt{x^2+y^2}-R,z)=r(\cos\phi,\sin\phi)$ 恢复第二个角。紧源的单射浸入是嵌入（命题 2.4），故它实际参数化了给定子流形。

把法向量写成 $t n$ 后，相加映射为
$$
p+t n=\bigl(R+(r+t)\cos\phi\bigr)e_\rho+(r+t)\sin\phi\, e_z.
$$
若 $|t|<\varepsilon\le\min\{r,R-r\}$，则 $0<r+t<R$，从而前两坐标的极径 $\rho$ 始终为正。由输出先恢复 $e_\rho$，再由 $(\rho-R,z)$ 的长度恢复 $r+t$，由它的单位方向恢复 $(\cos\phi,\sin\phi)$。这些都是光滑函数；角度本身在此只表示圆周点，不需要选全局实值角度分支。所得逆定义在下述开集：
$$
\{(x,y,z):\rho=\sqrt{x^2+y^2}>0,\quad
       r-\varepsilon<\sqrt{(\rho-R)^2+z^2}<r+\varepsilon\}.
$$
把逆代回便得到给定的输出点，因此相加映射在上述半径内为微分同胚。若 $\varepsilon>r$，允许 $t=-r$，固定 $\theta$ 时所有 $\phi$ 坍缩到同一个中心圆上的点。若 $\varepsilon>R-r$，允许 $t=R-r$ 且 $\phi=\pi$，此时所有 $\theta$ 给出原点。任一阈值被超过都会破坏单射性，所以最大半径正是所求值。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 解。** 以 $x$ 为坐标时，二阶导数为 $0$。换作 $y$ 后，映射 $y\mapsto x=y+y^2$ 在原点的导数为 $1$，确实是局部可逆坐标变换，而函数在新坐标中的表达式是 $y+y^2$，二阶导数为 $2$。原点不是临界点，因为 $df_0=dx\ne0$；换图公式中的那项 $DF_0[D^2x_0[u,v]]$ 在此不为零（对 $u=v=1$ 恰为 $2$）。因此两个二阶导数不同，正说明命题要求 $p$ 为临界点。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 解。** 在 $x\in S^m$，切向量为满足 $x\cdot v=0$ 的 $v$。限制函数的微分在这些方向上为 $2\sum_j\lambda_j x_jv_j$，所以临界条件是向量 $(\lambda_j x_j)_j$ 与 $x$ 平行。若两个不同的坐标 $x_i,x_j$ 非零，比例因子将同时等于 $\lambda_i$ 与 $\lambda_j$，矛盾。因此临界点恰是 $\pm e_j$。在 $\pm e_j$ 附近，取剩下 $m$ 个坐标 $u_i=x_i$（$i\ne j$），而 $x_j=\pm\sqrt{1-\sum_{i\ne j}u_i^2}$。代入得
$$
f=\lambda_j+\sum_{i\ne j}(\lambda_i-\lambda_j)u_i^2.
$$
各系数非零，故 Hessian 非退化。负系数共有 $j$ 个，因此 $\pm e_j$ 的指数都是 $j$。临界值 $\lambda_j$ 在两个对径点达到，所以临界值并非两两不同。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 解。** 原点处一阶导数为零，Hessian 矩阵为 $\begin{pmatrix}-2&2\\2&4\end{pmatrix}$，行列式 $-12<0$，两实特征值异号，因此指数为 $1$。令 $a=x-1$，在原点附近有 $a<0$，并且
$$
F=a\Bigl(x+\frac{y}{a}\Bigr)^2+
  \Bigl(2-\frac1a\Bigr)y^2.
$$
于是取 $X=\sqrt{-a}(x+y/a)$、$Y=\sqrt{2-1/a}\,y$，被开方数均严格为正，故两个函数光滑。它们在原点的 Jacobian 为 $\begin{pmatrix}1&-1\\0&\sqrt3\end{pmatrix}$，可逆，故构成局部坐标。在这些坐标中 $F=-X^2+Y^2$，是精确等式而不只是近似。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 解。** 因 $dF_{(x,y)}(u,v)=df_x(u)+dg_y(v)$，令 $v=0$ 或 $u=0$ 分别测试可知，$(x,y)$ 是临界点，当且仅当 $x,y$ 分别是两因子的临界点。在这种点的乘积坐标下，Hessian 是两因子 Hessian 的块对角矩阵，因而可逆，指数是两块负特征值数之和。设球面分别为 $S^m,S^n$，$m,n\ge1$。对末坐标高度，$df$ 在球面切空间上的限制为零当且仅当最后一个坐标轴平行于法向量 $x$，故只有两极。取其余坐标 $u$ 为图，北极高度 $\sqrt{1-\|u\|^2}$ 在 $0$ 处的 Hessian 为 $-I$，南极高度 $-\sqrt{1-\|u\|^2}$ 的为 $I$；指数分别为维数和 $0$。所以乘积上有四个临界点，指数为 $0,m,n,m+n$；若 $m=n$，中间相同指数仍对应两个不同临界点。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 解。** 在半径为 $\rho>0$ 的坐标开球中，把零水平条件写作 $\|u\|=\|v\|$。删去原点后共同半径 $r$ 严格为正，且 $\|(u,v)\|=\sqrt2 r<\rho$。故映射
$$
(\omega,\eta,r)\longmapsto(r\omega,r\eta),
\quad
(\omega,\eta,r)\in S^{\lambda-1}\times S^{m-\lambda-1}\times(0,\rho/\sqrt2)
$$
为双射，其逆取 $(u/\|u\|,v/\|v\|,\|u\|)$。该删点集合已是正则水平子流形：梯度 $(-2u,2v)$ 在非原点处非零。所给双射及逆是光滑限制，得到微分同胚。若 $\lambda=0$ 或 $m$，水平条件变成一个范数平方为零，唯一点是原点，删去后为空。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 解。** 每个 $d\varphi_j(x)$ 是第 $j$ 个环境坐标线性函数在 $T_xS^m$ 上的限制。任一 $T_xS^m$ 上的线性函数都可延拓到 $\mathbb R^{m+1}$：令它在法向直线 $\mathbb Rx$ 上为零，再用切、法直和定义。环境线性函数是坐标函数的线性组合，取限制就证明了张成性。

扰动后的函数是 $f_a(x)=(e_m+a)\cdot x$。若 $a=-e_m$，函数恒零，且 $m\ge1$ 所以 Hessian 零矩阵不可逆，所有临界点都退化。若 $b=e_m+a\ne0$，条件 $df_a=0$ 要求 $b$ 平行于 $x$，只有 $x=\pm b/\|b\|$ 这两点。用正交变换将 $b/\|b\|$ 对到最后一个坐标方向，再用两极图中的 $f_a=\pm\|b\|\sqrt{1-\|u\|^2}$，可得 Hessian 分别为 $\mp\|b\| I$，都非退化。故精确坏集只有 $\{-e_m\}$。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 解。** 导数与二阶导数为
$$
f_a'(x)=2x(2x^2+a),\qquad f_a''(x)=12x^2+2a.
$$
若 $a>0$，只有 $x=0$，临界值 $0$，二阶导数正、指数 $0$。若 $a=0$，仍只有 $0$ 且值为零，但 Hessian 为零，是退化点。若 $a<0$，有三点：$0$ 的值为 $0$ 且二阶导数 $2a<0$，指数 $1$；$\pm\sqrt{-a/2}$ 的值均为 $-a^2/4$，二阶导数 $-4a>0$，指数均为 $0$。所以非 Morse 的参数集是 $\{0\}$，而不同临界点达到同一值的参数集为 $(-\infty,0)$，两者不是同一集合。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 解。** 四个临界角为 $\theta_j=j\pi/2$（$j=0,1,2,3$），值依次是 $1,-1,1,-1$。在每个角周围取支撑半径小于 $\pi/8$、在角距不大于 $\pi/12$ 时为 $1$ 的光滑截断 $\chi_j$，支撑两两不交。定义 $g=f+\delta\sum_{j=0}^3 j\chi_j$，其中 $\delta>0$。在各内小弧上扰动是常数，故原临界点与 Hessian 不变。在其余角度，每个临界角到该角的距离至少为 $\pi/12$，因而 $|f'|=2|\sin(2\theta)|\ge1$。取 $K=\max_j\sup|\chi'_j|$，选 $\delta$ 使 $6\delta K<1$，则 $|g'-f'|\le6\delta K<1$，故这些角上不可能有新临界点。

新值依次为 $1,-1+\delta,1+2\delta,-1+3\delta$。若再取 $0<\delta<1/3$，这四个数两两不同。截断函数固定后，令 $\delta$ 趋于零可使扰动及其任意指定有限阶导数趋于零。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 解。** 写球面点为 $x=(w,z)$，其中 $z=f(x)$。由于 $a\le z\le b$ 且 $-1<a<b<1$，有 $\|w\|=\sqrt{1-z^2}>0$。所求映射与逆为
$$
(\omega,z)\mapsto(\sqrt{1-z^2}\,\omega,z),\qquad
(w,z)\mapsto(w/\|w\|,z).
$$
它们都光滑且互逆，也适用于 $m=1$（$S^0$ 只有两个点）。$e_m$ 是最后一个标准基向量，在球面切空间 $x^\perp$ 上的投影为 $e_m-zx$，故 $\nabla f=e_m-zx$、$\|\nabla f\|^2=1-z^2$。归一化梯度流满足
$$
\dot z=1,\qquad \dot w=-\frac{z}{1-z^2}\,w.
$$
由于 $\dot w$ 是 $w$ 的标量倍数，对 $w/\|w\|$ 求导得到零。因此该流以单位速度改变 $z$，却保持 $\omega=w/\|w\|$，正与上述乘积坐标一致。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 解。** $df=dt$ 处处非零。水平集 $f^{-1}(-1)$ 是一整条直线，而 $f^{-1}(0)$ 是删去一点的直线，后者有两个连通分支。若该高度带是以 $f^{-1}(-1)$ 为底的保高度乘积，则两个水平集都同胚于同一个底流形，连通分支数应相同，矛盾。

在欧氏内积下，梯度已经是单位向量 $(0,1)$。从 $(0,-1/2)$ 出发的流线为 $(0,-1/2+\tau)$，在 $\tau=1/2$ 到达删去的射线起点，无法作为 $U$ 内的流线继续。高度带不紧，所以定理中确保流在所需时间内可解的紧性论证不适用。不存在临界点并不是流的完备性条件。

</div>

# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 题解。** 对 $P=(X,Y,Z)\in S^2$，由球面方程得
$$
\|P-N\|^2=X^2+Y^2+(Z-1)^2=2(1-Z).
$$
南极 $S$ 到 $N$ 的距离为 $2$，故在题设的范围内，$D_\delta$ 不含 $S$，可以对其中所有点使用 $w$。去掉 $N$ 后，也可以使用 $z$。记 $\eta=w(P)$，由命题 1.1 的逆公式，
$$
\|P-N\|^2=\frac{4|\eta|^2}{1+|\eta|^2}.
$$
当 $0<\delta<2$ 时，距离条件等价于 $(4-\delta^2)|\eta|^2<\delta^2$。所以
$$
w(D_\delta)=\left\{\eta\in\mathbb C:|\eta|<\frac{\delta}{\sqrt{4-\delta^2}}\right\}.
$$
去掉 $N$ 就是去掉这个圆盘的中心。由命题 1.1 的转换 $\zeta=1/\eta$，取倒数将去心圆盘恰好送到
$$
z(D_\delta\setminus\{N\})=
\left\{\zeta\in\mathbb C:|\zeta|>\frac{\sqrt{4-\delta^2}}{\delta}\right\}.
$$
当 $\delta=2$ 时，条件为 $Z>-1$，所以 $D_2=S^2\setminus\{S\}$。此时 $w(D_2)=\mathbb C$。再去掉 $N$ 就得到两张图的交集，故 $z(D_2\setminus\{N\})=\mathbb C^\times$。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 题解。** 坐标图的充要条件为 $|a|\ne|b|$。令 $\Delta=|a|^2-|b|^2$。若 $y=L(\zeta)$，将 $y-c=a\zeta+b\bar\zeta$ 与其共轭联立，得到 $\Delta\zeta=\bar a(y-c)-b\overline{y-c}$。若 $\Delta\ne0$，则对每个 $y\in\mathbb C$，唯一可能的原像是
$$
\zeta=\frac{\bar a(y-c)-b\overline{y-c}}{\Delta}.
$$
写 $d=y-c$，代回 $a\zeta+b\bar\zeta$，得到
$$
\frac{|a|^2d-ab\bar d+ab\bar d-|b|^2d}{\Delta}=d.
$$
因此该式确实给出逆映射。正逆映射均连续，故 $L$ 是到 $\mathbb C$ 上的同胚。

若 $\Delta=0$ 且 $a=b=0$，则 $L$ 是常值映射。若 $\Delta=0$ 但 $|a|=|b|>0$，选实数 $\theta$ 使 $e^{i\theta}=-b/a$，再令 $v=e^{i\theta/2}$。因为 $v/\bar v=-b/a$，所以 $a v+b\bar v=0$，从而 $L(v)=L(0)$。这两种情形都没有单射。

在 $|a|\ne|b|$ 的条件下，按定义 1.2，相容要求 $L$ 和 $L^{-1}$ 都全纯。$L$ 的差商是 $a+b\bar h/h$，沿实轴和虚轴得到的极限分别是 $a+b$ 和 $a-b$。因此 $L$ 全纯必有 $b=0$。反过来，若 $b=0$，则 $a\ne0$，$L$ 与 $L^{-1}(y)=(y-c)/a$ 都是全纯的仿射函数。故相容的充要条件是 $b=0$ 且 $a\ne0$。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 题解。** $\widehat{\mathbb C}\setminus\{a\}$ 是开集，因为黎曼球面是 Hausdorff 空间。有限点 $\zeta\ne a$ 经 $t_a$ 一一对应到 $\mathbb C^\times$，逆式为 $u\mapsto a+1/u$；余下的 $\infty$ 对应 $u=0$。所以 $t_a$ 是到 $\mathbb C$ 的双射。与有限图 $z$ 的双向转换为
$$
u=\frac1{\zeta-a}\quad(\zeta\in\mathbb C\setminus\{a\}),\qquad
\zeta=a+\frac1u\quad(u\in\mathbb C^\times).
$$
两式在各自的定义域上连续且全纯。

在与 $w$ 的交集上，令 $s=w(\zeta)$、$u=t_a(\zeta)$。对交集中的有限点，代入 $\zeta=1/s$，再反解 $s$，得到
$$
u=\frac{s}{1-as},\qquad s=\frac{u}{1+au}.
$$
在 $\infty$ 处有 $s=u=0$，两式也成立。若 $a=0$，两图相同，转换的定义域均为 $\mathbb C$。若 $a\ne0$，交集删去了有限点 $0,a$；在 $w$ 图中删去的是读数 $w(a)=1/a$，在 $t_a$ 图中删去的是读数 $t_a(0)=-1/a$。故正向定义域是 $\mathbb C\setminus\{1/a\}$，反向定义域是 $\mathbb C\setminus\{-1/a\}$。

在零点附近，这两式证明了 $t_a$ 与其逆在剩下的一对点 $\infty,0$ 处也连续。结合有限区的公式，$t_a$ 是同胚。所有转换的分母在各自的定义域中都不为零，故转换全纯。按定义 1.2 和命题 1.3，$t_a$ 属于黎曼球面的极大复图册。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 题解。** 记 $n=\deg Q$，$q_n$ 为其首项系数。在 $s=w(\zeta)$ 坐标里，把 $s^nQ(1/s)$ 写成多项式
$$
Q_*(s)=q_n+q_{n-1}s+\cdots+q_0s^n.
$$
它在零点的值非零，所以在零点附近不为零。这同时说明：无论 $P$ 如何，原商都在 $\infty$ 的某个去心邻域内有定义。若 $P\equiv0$，商在该邻域恒为零，可全纯延拓，值为 $0$。

若 $P\not\equiv0$，记 $m=\deg P$、$p_m$ 为其首项系数。同样定义多项式 $P_*(s)=s^mP(1/s)$，其在零点的值为 $p_m$。在去心圆盘上，
$$
R(1/s)=s^{n-m}\frac{P_*(s)}{Q_*(s)}.
$$
其中 $P_*/Q_*$ 在零点附近全纯，在零点的值为 $p_m/q_n\ne0$。因此 $m<n$ 时可去，延拓值为 $0$；$m=n$ 时可去，延拓值为 $p_m/q_n$；$m>n$ 时，按定义 1.8 和命题 1.9，极点阶数恰为 $m-n$。

对于题给的商，在 $\zeta\ne1,-1$ 时约去 $\zeta-1$，得到
$$
\frac{\zeta^2+\zeta+1}{\zeta+1}.
$$
它在 $1$ 附近分母非零，故 $1$ 处可去，延拓值为 $3/2$。在 $-1$ 处用中心坐标 $\xi=\zeta+1$，分母为 $\xi$，分子在 $\xi=0$ 处为 $1$，故有一阶极点。在 $\infty$ 处，原分子、分母的次数差为 $3-2=1$，故也有一阶极点。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 题解。** 源和靶都用例 1.6 的 $w$ 图。源点不等于 $0$ 时，靶点也不等于 $0$，所以可以在整个源图中计算。对 $s\ne0$，
$$
(w\circ F_k\circ w^{-1})(s)=\frac1{(1/s)^k}=s^k.
$$
$s=0$ 对应源点 $\infty$，其靶点也是 $\infty$，读数为 $0$。因此整个坐标表达式就是多项式 $s^k$，由定义 1.7，$F_k$ 在 $\infty$ 全纯。

若 $k=1$，$F_k$ 是恒等映射，限制在任意开邻域上都是到其像的同胚。若 $k\ge2$，任取 $\infty$ 的一个开邻域，与 $w$ 图的定义域相交后，其坐标像含有以零为中心的小圆盘。取充分小的 $r>0$，则 $r$ 和 $r e^{2\pi i/k}$ 是圆盘内两个不同的读数，却有相同的 $k$ 次幂。所以 $F_k$ 限制在任何这样的邻域上都不是单射，更不可能是同胚。

若靶空间改为 $\mathbb C$，就不对函数值再取 $w$ 读数。此时用源坐标 $s$ 写出的复值函数是 $s^{-k}$。按定义 1.8，分子可以取常数 $1$，故它在 $\infty$ 有 $k$ 阶极点。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解答。** 按第一章 1.3 节，源端和目标端分别用 $u=1/z$ 与 $v=1/w$ 作倒数坐标，在无穷远点都取零。在零附近，
$$
s=\frac{u}{1-u},\qquad t=\frac{2v}{1+v}.
$$
右边分别是零附近的全纯函数，在零处的导数分别为 $1$ 和 $2$。由命题 2.4 证明中所述的全纯反函数定理，它们在缩小后的邻域内给出可逆的坐标变换，因此 $s,t$ 确实是中心坐标。

当 $s\ne 0$ 时，$z=1+1/s$，而 $w=z^3$。代入得到
$$
t=\frac{2s^3}{(1+s)^3+s^3}.
$$
分母在零处为 $1$，所以这个式子也适用于 $s=0$，其中首个非零泰勒项是 $2s^3$。由定义 2.2，$e_\infty(F_3)=3$。这里首项系数与倒数坐标中的系数不同，次数仍相同，符合命题 2.3。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解答。** 当 $p$ 有限且非零时，$z^{-n}$ 是 $p$ 附近的全纯函数。在源点和像点都用平移得到的中心坐标，局部表达式在零处的导数为 $-np^{-n-1}\ne0$。按命题 2.3，此时指数为一。

在 $p=0$ 时，源坐标取 $s=z$，像点是 $\infty$，目标端用第一章 1.3 节的倒数坐标 $v=1/w$，在 $\infty$ 处取零。对接近零的非零 $z$，$|z^{-n}|$ 足够大，落在该目标图中，而且 $v(G_n(z))=z^n$。中心处两边也都等于零。在 $p=\infty$ 时，源端用倒数坐标 $s=1/z$，目标端在像点 $0$ 取 $v=w$，同样得到 $v(G_n(z))=s^n$，包括 $s=0$。这些坐标式在两个中心处都连续、全纯且不局部恒定，按定义 2.1 和定义 2.2，两个端点的指数都是 $n$。

纤维 $G_n^{-1}(0)=\{\infty\}$ 与 $G_n^{-1}(\infty)=\{0\}$ 的带权计数都是 $n$。若 $a$ 有限且非零，原像方程等价于 $z^n=1/a$。由式 (2.1) 有 $n$ 个不同的非零解，每个指数为一。因此每条纤维都有限，且带权计数都为 $n$，由定义 2.6 得 $\deg G_n=n$。特别地，$n=1$ 时两个端点也都不分歧。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解答。** 取
$$
z_*(t)=R^{1/m}\exp(it/m).
$$
它是连续的，初值为 $R^{1/m}$，且其 $m$ 次幂等于 $a(t)$。若 $z(t)$ 是另一条满足条件的连续路径，由于 $a(t)$ 有限且非零，$z(t)$ 也总是有限且非零。于是比值 $z(t)/z_*(t)$ 连续，且其 $m$ 次幂恒为一。由式 (2.1)，它只取有限个值。区间 $[0,\infty)$ 是连通的，而有限个互异复数可用小圆盘彼此隔开，所以这个连续比值只能是常数。由初值得该常数为一，故路径唯一。

第一次在正时间回到起点，要求 $\exp(it/m)=1$，所以最小的 $t>0$ 是 $2\pi m$。目标值每经过 $2\pi$ 的时间绕行一圈，因此首次回到起点时，目标已经完整绕行 $m$ 圈。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解答。** 分别在 $p,F(p),G(F(p))$ 取中心坐标，并给 $F$ 的目标端和 $G$ 的源端用同一张图。令 $a=e_p(F)$、$b=e_{F(p)}(G)$。由定义 2.2，两段局部表达式可写为 $f(s)=s^a A(s)$ 与 $g(t)=t^b B(t)$，其中 $A(0)B(0)\ne0$。缩小邻域后，复合映射的局部表达式是全纯函数
$$
g(f(s))=s^{ab}A(s)^b B(f(s)).
$$
后两个因子的乘积在零处为 $A(0)^bB(0)\ne0$，所以这个表达式不局部恒定，且首个非零项为 $ab$ 次项。由定义 2.2 和命题 2.3，$e_p(G\circ F)=ab$。

若存在题设的 $H$，则 $H(0)=0$，且 $H$ 在零处不局部恒定，否则 $H(z)^2$ 也会局部恒定。取 $G(w)=w^2$，其在零处的指数为二。恒等映射在零处的指数为一，因而由刚证得的公式，$1=2e_0(H)$。分歧指数是正整数，这个等式不可能成立，所以不存在这样的 $H$。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解答。** 在有限点 $p$，取源坐标 $s=z-p$ 和目标坐标 $v=w-P(p)$。局部表达式是
$$
P(p+s)-P(p)=(3p^2-3)s+3p\,s^2+s^3.
$$
它在每个有限点都全纯且不局部恒定。若 $p\ne 1,-1$，一次项非零，故指数为一。若 $p=1$ 或 $p=-1$，一次项为零而二次项非零，故指数为二。

在无穷远点，两端都用第一章 1.3 节的倒数坐标，在无穷远点取零。由于 $|P(z)|\ge |z|^3-3|z|$，当 $|z|$ 足够大时，像确实落在目标图内。令 $s=1/z$，则局部表达式为
$$
v(P(z))=\frac{s^3}{1-3s^2}.
$$
分母在零处等于一，上式在零处取零，正好符合指定的 $P(\infty)=\infty$。因此按定义 2.1 和定义 2.2，映射在无穷远点全纯且不局部恒定，指数为三。分歧点正好是 $1,-1,\infty$，其像依次为 $-2,2,\infty$。

无穷远纤维只有 $\infty$，带权计数为三。对于两个有限的分歧值，利用
$$
P(z)+2=(z-1)^2(z+2),\qquad P(z)-2=(z+1)^2(z-2),
$$
可得 $P^{-1}(-2)=\{1,-2\}$，$P^{-1}(2)=\{-1,2\}$。两条纤维都是一个指数为二的点和一个指数为一的点，带权计数为三。对其余每个有限值 $a$，按代数学基本定理，$P(z)-a$ 按重数有三个根。根不可能是 $1$ 或 $-1$，故由上面的有限点展开，每个根都是单根，指数也均为一。于是所有纤维都有限，带权计数都是三，由定义 2.6 得 $\deg P=3$。不同原像不足三个的，正好是上面列出的三条分歧值纤维。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解答。** 在每个分支值的纤维中，至少有一点的指数大于 $1$。由式 (3.1)，指数之和为 $2$，所以该点指数恰为 $2$，且纤维中没有别的点。另两个顶点不是分支值，各有两个不同的原像。故提升后的顶点数为 $4\cdot 1+2\cdot 2=8$。

由引理 3.3，每条开边、每个开三角形都提升为两片，所以边数为 $24$，面数为 $16$。因此
$$
\chi(X)=8-24+16=0.
$$
由 $\chi(X)=2-2g_X$，得 $g_X=1$。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解答。** $\infty$ 的原像只有 $\infty$。在源中用 $u=1/z$，在目标中用倒数坐标，得到
$$
\frac{1}{h(1/u)}=\frac{u^4}{(1-u^2)^2}.
$$
因此 $e_\infty=4$，由式 (3.1) 得 $d=4$。有限点处，
$$
h'(z)=4z(z-1)(z+1).
$$
导数在 $0,1,-1$ 各有一个一阶零点，故这三个点的局部指数都是 $2$，其余有限点的指数为 $1$。

分支值是 $0,1,\infty$。方程 $h(z)=0$ 给出 $h^{-1}(0)=\{1,-1\}$，两点指数均为 $2$。方程 $h(z)=1$ 等价于 $z^2-1=\pm1$，所以 $h^{-1}(1)=\{0,\sqrt 2,-\sqrt 2\}$，指数依次为 $2,1,1$。最后，$h^{-1}(\infty)=\{\infty\}$，指数为 $4$。

分歧点有 $4$ 个，分支值有 $3$ 个，而 $R(h)=3\cdot(2-1)+(4-1)=6$。定理 3.4 右端是 $4\cdot2-6=2$，等于源球面的欧拉数。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解答。** 若 $d=1$，由式 (3.1)，每条纤维恰有一个点，且其指数为 $1$。所以 $f$ 是双射。由第 2.1–2.3 节的局部形式，指数为 $1$ 时映射有全纯局部逆；这些局部逆都是同一集合逆映射的限制，故 $f^{-1}$ 全纯。

若 $Y$ 是黎曼球面且 $f$ 无分歧，则 $R(f)=0$。由定理 3.4，
$$
2-2g_X=\chi(X)=2d.
$$
由于 $g_X\ge 0$ 且 $d$ 是正整数，只能有 $d=1$。因此这样的映射也必双全纯。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解答。** 将两个亏格代入定理 3.4，得
$$
6=2d+R(f).
$$
因为 $R(f)\ge 0$，且 $d$ 是大于 $1$ 的整数，所以 $d$ 只能是 $2$ 或 $3$。

当 $d=2$ 时，$R(f)=2$。对任一分支值，式 (3.1) 表明其纤维恰有一个点，且指数为 $2$；否则该纤维的指数之和会超过 $2$。所以每个分支值恰贡献 $1$，分支值有两个。当 $d=3$ 时，$R(f)=0$，没有分歧点，也没有分支值。因此允许的组合是 $(d,\#B)=(2,2)$ 或 $(3,0)$。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解答。** 任取 $p\in X$，记 $q=f(p)$，$a=e_p(f)$，$b=e_q(g)$。先固定 $g(q)$ 附近以它为原点的坐标 $v$。由第 2.1–2.3 节的局部形式，可选 $q$ 附近的坐标 $w$，使 $v\circ g=w^b$。再把这个 $w$ 作为 $f$ 的目标坐标，选 $p$ 附近的源坐标 $z$，使 $w\circ f=z^a$。于是
$$
v\circ g\circ f=(w\circ f)^b=z^{ab},
$$
所以 $e_p(g\circ f)=ab$。

两映射均满射，故复合也是非常值全纯映射。利用 $ab-1=(a-1)+a(b-1)$，按 $f$ 的纤维归组，可得
$$
\begin{aligned}
R(g\circ f)
&=R(f)+\sum_{q\in Y}(e_q(g)-1)
                 \sum_{p\in f^{-1}(q)}e_p(f)\\
&=R(f)+d\,R(g).
\end{aligned}
$$
外层求和只有 $g$ 的分歧点会贡献非零项。最后一步用的是式 (3.1)：每条 $f$ 的纤维按指数计数都等于 $d$，包括那些含有 $f$ 的分歧点的纤维。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解。** 约分后 $R=2+5/D$。由于 $D(4)=6\cdot 9=54$，原式在 $4$ 的间断可去，延拓值为 $R(4)=2+5/54=113/54$。

在 $D$ 的根处，约分后分子 $2D+5$ 不为零，故 $-2$ 是一阶极点，$1$ 是二阶极点。分子、分母都为三次且互素，所以按命题 4.8，无穷远点不是极点，次数为 $3$。

在任何不是极点的有限点，$5/D$ 都不为零，故没有有限点映到 $2$。在无穷远点用 $t=1/z$，有
$$
R(1/t)-2=\frac{5t^3}{(1+2t)(1-t)^2}.
$$
右边在 $t=0$ 有三阶零点。因此 $R^{-1}(2)=\{\infty\}$，该点的局部次数为 $3$。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解。** 有理式已约分，故按命题 4.8，次数为 $4$；$0$ 和 $\infty$ 都是二阶极点，给出 $\infty$ 的整条纤维。对两个有限目标值，由
$$
S(z)=\frac{(z^2+1)^2}{z^2},
\qquad
S(z)-4=\frac{(z^2-1)^2}{z^2}
$$
可知 $0$ 的纤维是 $\{i,-i\}$，$4$ 的纤维是 $\{1,-1\}$，四个点的局部次数都是 $2$。在有限非零点，
$$
S'(z)=2z-2z^{-3}=\frac{2(z^4-1)}{z^3}.
$$
命题 2.3 说明只有导数为零处才可能分歧。因此上述四点和两个极点已穷尽全部分歧点；恰有 $0,4,\infty$ 三个分支值。三条分支纤维都有两个不同原像，各比非分支纤维少两个点。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解。** 在任意 $p\in X$ 附近取中心坐标 $t$。由题设和定义 4.2，可写成 $f=t^k u(t)$、$g=t^k v(t)$，其中 $u,v$ 在中心都不为零。约去共同的因子后，$f/g=u/v$ 在 $p$ 附近全纯且在 $p$ 不为零。故商在整个 $X$ 上延拓为处处非零的全纯函数。若商非恒定，定理 4.5 说明它的极阶总和为正，与它没有极点矛盾。因此商是非零常数 $c$，即 $f=cg$。

只要求集合相同则不成立。在球面上取 $f(z)=(z-1)/(z+2)$，$g=f^2$。两者都只在 $1$ 有零点，只在 $-2$ 有极点，在无穷远处都取值 $1$。但 $g/f=f$ 非恒定，所以它们不相差一个常数因子。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解。** 由定理 4.5，$f$ 的次数等于极阶总和，这里是 $1$。球面值映射满足练习 3.3 的条件，因而是双全纯映射。不妨在 $p$ 取中心坐标 $t$，写 $f=t^{-1}u(t)$、$g=t^{-1}v(t)$，其中 $u(0),v(0)$ 非零。取 $a=v(0)/u(0)\ne0$，则 $v-au$ 在 $0$ 处至少有一阶零点，故 $g-af=t^{-1}(v-au)$ 在 $p$ 处全纯延拓。在其他点它也全纯。由定理 4.5 后的推论，$g-af$ 是常数 $b$。若还有 $g=a'f+b'$，则 $(a-a')f=b'-b$；$f$ 非恒定，所以 $a'=a$、$b'=b$。

球面上 $f(z)=z^2$ 只有一个极点 $\infty$，但极阶为 $2$，且 $f(1)=f(-1)$，故不双全纯。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解。** 由定理 4.5，$F$ 满射，故若 $R\circ F$ 恒定，$R$ 也恒定，矛盾。记 $H=R\circ F$。给定 $b\in\widehat{\mathbb C}$，按中间值 $w=F(p)$ 将 $H^{-1}(b)$ 分组。练习 2.4 给出 $e_p(H)=e_p(F)e_w(R)$；按定理 4.5，
$$
\deg H
=\sum_{w\in R^{-1}(b)}e_w(R)\sum_{p\in F^{-1}(w)}e_p(F)
=\deg F\sum_{w\in R^{-1}(b)}e_w(R)
=\deg F\,\deg R.
$$

特别地，$R(w)=1/(w-a)^2$ 只在 $a$ 有二阶极点，只在 $\infty$ 有二阶零点（用 $s=1/w$ 得 $R=s^2/(1-as)^2$）。所以 $H$ 的极点恰是 $f(p)=a$ 的点，其阶为 $-2\operatorname{ord}_p(f-a)$；零点恰是 $f$ 的极点，其阶为 $-2\operatorname{ord}_p(f)>0$。这两类之外，$H$ 全纯且不为零。按定理 4.5，这两类的零阶、极阶总和各为 $2\deg F$，与 $\deg R=2$ 一致。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 题解。** 约去公因子后，同一个亚纯函数写成
$$
f(z)=\frac{z-1}{3(z-4)}.
$$
由定义 5.1，$1$ 是一阶零点，$4$ 是一阶极点；其余有限点处分子与分母都不为零。由命题 5.2，分子与分母同为一次，所以无穷远处的阶为零，函数值为首项系数之比 $1/3$。因此
$$
\operatorname{div}(f)=[1]-[4].
$$
约分后的分母在 $-2$ 与 $1$ 处都非零，可以代入求值，得到
$$
f(-2)=\frac{-3}{3(-6)}=\frac16,\qquad f(1)=0,\qquad f(\infty)=\frac13.
$$
原式在 $-2$ 处分子、分母的阶完全抵消，在 $1$ 处则还剩一阶零点。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 题解。** $\deg D_k=1+k-2+1=k$，所以由定理 5.7，恰好在 $k=0$ 时 $D_k$ 是主除子。此时 $0$ 不在除子的支集里，即它的系数为零。所有实现 $D_0$ 的函数为
$$
f(z)=c\frac{z+1}{(z-1)^2},\qquad c\ne 0.
$$
未乘常数的分式在 $0$ 处取值为 $1$，所以 $f(0)=2$ 唯一确定 $c=2$。所求函数为 $2(z+1)/(z-1)^2$；按命题 5.2，它在 $\infty$ 处的阶确为 $2-1=1$。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 题解。** 先设 $p=a$ 是非零有限点。在 $a$ 处取坐标 $z-a$，在 $T(a)=1/a$ 处取坐标 $\zeta-1/a$，其中 $\zeta$ 是目标的有限坐标。代入 $\zeta=T(z)$ 后，
$$
\frac{1}{z}-\frac{1}{a}=(z-a)\frac{-1}{az}.
$$
因子 $-1/(az)$ 在 $a$ 处全纯且非零。由定义 5.1 的局部分解，把目标坐标换成这个乘积，坐标的整数次幂只会多出一个全纯非零因子，所以阶不变。

在 $p=0$ 处，源坐标是 $z$，目标点是 $\infty$，目标坐标 $1/\zeta$ 代入后正是 $z$。在 $p=\infty$ 处，源坐标是 $1/z$，目标点是 $0$，目标坐标 $\zeta$ 代入后正是 $1/z$。这两种情形的阶也不变，故所证等式对每个 $p$ 成立。

由于 $T$ 交换 $0$ 与 $\infty$，并把 $1/2$ 映到 $2$，因此
$$
\operatorname{div}(f\circ T)=2[\infty]-[1/2]-[0].
$$
其他各点都被映到原除子系数为零的点，不会产生新项。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 题解。** 在 $p$ 处取局部坐标 $t$。按定义 5.1，写 $f=t^m u$、$g=t^n v$，其中 $u,v$ 全纯且在 $0$ 处非零。不妨交换 $f,g$ 使 $m\le n$，则
$$
f+g=t^m\bigl(u+t^{n-m}v\bigr).
$$
括号里的函数全纯，又因 $f+g$ 不恒为零而不恒为零，所以它在原点的阶非负。这就给出 $\operatorname{ord}_p(f+g)\ge m$。若 $m<n$，括号在原点的值是 $u(0)\ne 0$，故阶恰为 $m$。

对题给的 $f,g$，命题 5.2 给出 $\operatorname{ord}_\infty f=\operatorname{ord}_\infty g=-1$，而
$$
f(z)+g(z)=\frac{z^2-(z+1)(z-1)}{z-1}=\frac{1}{z-1}.
$$
再用命题 5.2，和在 $\infty$ 处的阶为 $1$，严格大于 $-1$。这里相加不但消除了极点，还在无穷远处留下了一个零点。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 题解。** 若 $h^2=f$，由定义 5.1 的乘法规则，对每个 $p\in S$ 都有 $\operatorname{ord}_p f=2\operatorname{ord}_p h$，所以各有限点的阶必为偶数。

反过来，设各有限点的阶都是偶数。由命题 5.5，$\operatorname{ord}_\infty f$ 是有限点各阶之和的相反数，因此也是偶数。把 $\operatorname{div}(f)$ 的每个系数除以二，得到整数系数的零次除子 $D$。按定理 5.7，可取
$$
R(z)=\prod_{\substack{a\in\mathbb C\\ \operatorname{ord}_a f\ne 0}}
(z-a)^{\operatorname{ord}_a f/2},
\qquad \operatorname{div}(R)=D.
$$
此积只有有限个因子。于是 $\operatorname{div}(R^2)=2D=\operatorname{div}(f)$。由定理 5.7 中的唯一性，两者只差一个非零常数因子，即 $f=C R^2$。若要确定 $C$，可取一个既不是 $f$ 的零点也不是其极点的有限点 $b$，代入 $C=f(b)/R(b)^2$。

取一个复数 $c$ 使 $c^2=C$，则 $cR$ 和 $-cR$ 都是所求函数。任何满足 $h^2=f$ 的有理函数都有 $\operatorname{div}(h)=D$，所以必为 $R$ 的某个非零常数倍，而这个常数的平方必须是 $C$。因此没有其他解。若 $f$ 是非零常数，上面的积为空积，答案就是它的两个复数平方根。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 题解。** 系数分子 $z^2+1$ 在 $i,-i$ 各有一个一阶零点，且两个点都不在分母的零点上。有限极点在 $0,1$，阶分别是 $-2,-1$。拆成部分分式，
$$
\frac{z^2+1}{z^2(z-1)}=-\frac1{z^2}-\frac1z+\frac2{z-1},
$$
所以在 $0,1$ 的留数分别为 $-1,2$。在 $\infty$ 取 $w=1/z$，整个微分写成
$$
-\frac{1+w^2}{w(1-w)}\,dw .
$$
故无穷远处有一阶极点，留数为 $-1$；没有其他零点或极点。除子次数为 $1+1-2-1-1=-2$，留数之和为 $-1+2-1=0$。这里在 $0$ 的最高阶是二阶，留数仍要看 $z^{-1}dz$ 的系数，不能读成 $-2$ 或直接读最高阶系数。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 题解。** 有限两点的留数和为 $3-1=2$，与无穷远处的 $-2$ 抵消。按定理 6.8，
$$
\omega=\left(\frac2{z^2}+\frac3z-\frac1{z-1}-4z\right)dz.
$$
末项在 $\infty$ 变成 $4w^{-3}dw$；有限点的分式在 $w=0$ 只留下 $-2w^{-1}dw$ 的主部，不产生 $w^{-2}dw$。原式在其他有限点全纯，所以是满足全部条件的微分。两份满足条件的微分相减则球面上全纯，必为零，故唯一。若仅把无穷远处的留数改成 $-1$，总和为 $1$，违反紧曲面的留数定理，不能再有解。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 题解。** 在源有限区坐标中，
$$
F^*\eta=\frac{m z^{m-1}}{z^m-1}\,dz .
$$
目标的 $\eta$ 在 $1$ 有一阶极点、留数为 $1$，在 $\infty$ 有一阶极点、留数为 $-1$，其余点既不为零也不为极。源点 $0,\infty$ 的分歧指数为 $m$；其余为 $1$。故 $0$ 的阶是 $m-1$，是唯一零点。每个 $m$ 次单位根处是简单极点，留数为 $1$。$\infty$ 的阶是 $m(-1)+(m-1)=-1$，也是简单极点，但留数为 $m(-1)=-m$。其余点的阶都是零。留数总和为 $m-m=0$，除子次数为 $(m-1)-m-1=-2$。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 题解。** 在 $m$ 阶极点处写 $f=z^{-m}u(z)$，$u(0)\ne0$，则
$$
df=z^{-m-1}\bigl(-m u(z)+z u'(z)\bigr)\,dz .
$$
括号在零点不消失，所以 $df$ 的阶为 $-(m+1)$。由 Laurent 级数求导，任一亚纯函数的导数都没有 $z^{-1}dz$ 项，因而留数为零。若 $f$ 在普通点全纯且非局部恒定，写 $f-f(p)=z^e v(z)$、$v(0)\ne0$，同样求导得阶 $e-1$。

这些事实给出球面上留数全零的必要性。反过来，按定理 6.8 用主部表示 $\omega$：由于每个有限点的留数为零，所有有限点的分式项都是 $c_{a,j}(z-a)^{-j}dz$，且 $j\ge2$；剩余的是一个多项式乘 $dz$。对每个分式项取 $c_{a,j}(z-a)^{1-j}/(1-j)$ 为原函数，对多项式逐项积分。它们的和是有理函数，微分在有限区等于 $\omega$；两边都是球面亚纯微分，所以在无穷远处也相等。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 题解。** 三点有限时，可用坐标
$$
t(z)=\frac{(z-p_1)(p_2-p_3)}{(z-p_3)(p_2-p_1)}
$$
将它们送到 $0,1,\infty$。若原来有一点为无穷远，先用 $z\mapsto1/(z-\beta)$ 把三点都移到有限区，其中 $\beta$ 选在三点之外，再用同一公式。留数与坐标无关，故所求微分在新坐标里为
$$
r_1\frac{dt}{t}+r_2\frac{dt}{t-1}
=\frac{(r_1+r_2)t-r_1}{t(t-1)}\,dt .
$$
两项分别给 $0,1$ 的留数 $r_1,r_2$，在无穷远处给 $-r_1-r_2=r_3$。三个留数都非零，所以三个极点都是一阶。由定理 6.8 这是唯一答案。由于 $r_1+r_2=-r_3\ne0$，分子在 $t=r_1/(r_1+r_2)$ 有唯一一阶零点；$r_1,r_2\ne0$ 保证该点不在 $0,1$。这也和除子次数 $1-3=-2$ 一致。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 题解。** 后两项已经是 $d(-b/z+cz^2/2)$。所以所有周期都是 $2\pi i a$ 的整数倍，单位圆实现 $2\pi i a$。按定理 7.3，单值全纯原函数存在恰在 $a=0$ 时，此时 $-b/z+cz^2/2$ 就是原函数。按定理 7.4，在 $\mathbb C^\times$ 上写成 $df/f$ 的条件是 $a\in\mathbb Z$，因为微分在这个开集上根本没有极点。直接的答案是
$$
f(z)=Cz^a\exp\!\left(-\frac b z+\frac c2 z^2\right),\qquad C\ne0 .
$$
若要求 $f$ 在整个球面亚纯，则 $df/f$ 在任何点至多有一阶极点。$b\ne0$ 会使 $\omega$ 在 $0$ 有二阶极点；$c\ne0$ 会使 $\omega$ 在 $\infty$ 有三阶极点（$cz\,dz=-c w^{-3}dw$）。因此须 $b=c=0$。反过来，在这两个系数为零且 $a$ 为整数时，$f=Cz^a$ 是球面上的亚纯函数，确实满足要求。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 题解。** 用 $w$ 作目标有限区坐标，则
$$
\pi_m^*\left(a\frac{dw}{w}\right)=am\frac{dz}{z}.
$$
绕源原点一圈的周期是 $2\pi i\,am$，其他周期都是它的整数倍。因此按定理 7.3，覆盖上有单值全纯原函数当且仅当 $am=0$，即 $a=0$；按定理 7.4，有乘性原函数当且仅当 $am\in\mathbb Z$，此时可取 $f(z)=z^{am}$。例如 $a=1/3,m=3$ 时，原曲面上的周期 $2\pi i/3$ 不在 $2\pi i\mathbb Z$，没有乘性原函数；覆盖上拉回是 $dz/z$，可取 $f(z)=z$。覆盖并没有消去周期，只是使这一圈对应的周期乘了 $m$。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 题解。** 按命题 7.6，沿两条生成回路的周期分别是 $c$ 和 $c\tau$。若 $\omega=df/f$，定理 7.4 要求 $c=2\pi i m$、$c\tau=2\pi i n$，其中 $m,n\in\mathbb Z$。若 $c\ne0$，则 $m\ne0$，所以 $\tau=n/m$ 是实数，与 $\operatorname{Im}\tau>0$ 矛盾。因此 $c=0$。

也可不算周期。全纯的 $df/f$ 不允许 $f$ 有零点或极点，因为零点或极点处的阶是一个非零整数，定理 7.4 的局部公式使它成为非零留数。因此 $f$ 是紧连通曲面上的有限值全纯函数，由最大模原理只能恒定，所以 $df/f=0$。常数非零的 $f$ 也确实给出 $c=0$ 的情况。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 题解。** 对每个有限极点 $a$，令 $m_a=\operatorname{Res}_a\omega\in\mathbb Z$，并取
$$
f(z)=\prod_a(z-a)^{m_a}.
$$
负指数允许，空积取 $1$，所以 $f$ 是非零有理函数。由乘积法则，$df/f=\sum_a m_a\,dz/(z-a)$，与 $\omega$ 在所有有限极点的主部相同。在无穷远处，
$$
f(1/w)=w^{-\sum_a m_a}\prod_a(1-aw)^{m_a}.
$$
第二个因子在 $w=0$ 全纯非零，故 $df/f$ 在 $\infty$ 的留数是 $-\sum_a m_a$。按定理 6.5，这恰是 $\omega$ 在 $\infty$ 的留数；两者在那里也都至多有简单极点。于是差 $\omega-df/f$ 在全球全纯，只能为零。无穷远处的指数由所有有限因子的增长共同决定，无须再添加一个有限区的因子。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 题解。** 将 $\omega$ 乘一个模为一的常数旋转这条直线，设所有周期已为实数。固定基点 $p_0$，定义
$$
u(p)=\operatorname{Im}\int_{p_0}^p\omega .
$$
改变道路只变更一个实周期，故 $u$ 单值。每个小坐标圆盘上，$u$ 与局部全纯原函数的虚部只差常数，因此它是实调和函数。由紧致性，$u$ 在某点取到全局最大值。调和函数的局部最大值原理使取最大值的集合是开的；它也闭，因此连通性给出 $u$ 恒定。在每张图内，局部全纯原函数虚部恒定，Cauchy–Riemann 方程迫使其导数为零，故旋转后的微分为零，原微分也为零。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 题解。** $(s,t)\in[0,1]^2$ 正向参数化基本平行四边形，因为坐标 Jacobian 为 $\operatorname{Im}\tau>0$。第一、第二基周期分别来自 $s,t$ 各走一圈，所以 $\eta,\zeta$ 的周期为 $(p,q)$ 与 $(p',q')$。另一方面
$$
\eta\wedge\zeta=(pq'-qp')\,\mathrm ds\wedge\mathrm dt.
$$
积分等于 $pq'-qp'$，与 (8.2) 一致。又 $dz=ds+\tau\,dt$、$d\bar z=ds+\bar\tau\,dt$，故 $dz\wedge d\bar z=(\bar\tau-\tau)ds\wedge dt=-2i\operatorname{Im}\tau\,ds\wedge dt$。乘 $i/2$ 并积分，得到 $\operatorname{Im}\tau$，也就是这张基本平行四边形的欧氏面积。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 题解。** 在曲面既定定向下，如果反转了环带切向，为了使“切向在前、横向在后”仍正向，就必须把横向正方向一并倒转。所以每个从一侧到另一侧的横贯，原先读 $1$ 现在读 $-1$，原先读 $-1$ 现在读 $1$；未横贯仍读零。故 $\int_\gamma\chi_{-c}=-\int_\gamma\chi_c$。具体有
$$
A_j(\theta_i)=\delta_{ij},\quad B_j(\theta_i)=0,\qquad
A_j(\psi_i)=0,\quad B_j(\psi_i)=\delta_{ij}.
$$
将这些读数代入 (8.2)，
$$
\int_X\theta_i\wedge\psi_j=\sum_k\delta_{ik}\delta_{jk}=\delta_{ij},\qquad
\int_X\theta_i\wedge\theta_j=0.
$$
如果交换两形式的顺序，楔积改变符号，与交叉配对的反对称性一致。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 题解。** 第一份指定数据给
$$
\overline A^{\mathsf T}B=(1,-i)\cdot(-i,1)=-2i,
$$
其虚部为负，违反 (8.4)，所以一条全纯微分也不可能这样实现。后面两份数据对自身分别给 $\operatorname{Im}\overline{A^{(j)}}^{\mathsf T}B^{(j)}=1$，皆通过各自的正性检查。但把两份放在一起，(8.3) 的左边为
$$
(A^{(1)})^{\mathsf T} B^{(2)}-(B^{(1)})^{\mathsf T}A^{(2)}
=0-1=-1.
$$
这与两个全纯一形式的楔积点态为零矛盾。所以各自的正性虽为必要条件，却不能替代它们之间的双线性关系。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 题解。** 有 $a_i\cdot b'_j=\delta_{ij}$、$a_i\cdot a_j=0$；而
$$
b_i'\cdot b_j'=S_{ij}-S_{ji}=0
$$
由对称性成立。这是一组同调基，因为变换的逆是将 $S$ 改为 $-S$。将周期写成列向量，变换下 $A'=A,\ B'=B+SA$。于是用 $\eta,\zeta$ 计算 (8.2) 时，新的右边比旧的多
$$
A(\eta)^{\mathsf T}S A(\zeta)-(S A(\eta))^{\mathsf T}A(\zeta)
=A(\eta)^{\mathsf T}(S-S^{\mathsf T})A(\zeta)=0.
$$
对正性式，增量是 $\operatorname{Im}(\overline A^{\mathsf T} S A)$，因为 $S$ 实对称，所以 $\overline A^{\mathsf T} S A$ 等于其复共轭，是实数，故这一项也不变。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 题解。** 令 $W=\sum_i\overline{A_i(\omega)}B_i(\omega)$。按所给共轭关系，$\sum_i\overline{A_i(\nu)}B_i(\nu)=\overline W$，故两条全纯微分在 (8.4) 中的面积分别为 $\operatorname{Im}W$ 与 $-\operatorname{Im}W$。它们都是非负数；和为零，故各自为零。由等号判据，两条微分都为零。虽然把 $\omega$ 取点态复共轭确实会共轭所有周期，但局部的 $\overline{f}\,\mathrm d\bar z$ 属于反全纯类型，而不是全纯类型。要想用一条全纯微分实现它的周期，在非零情形会违反上述正性。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 题解。** $\eta=\mathrm d(xy)$，因而闭；由 (9.1)，$\star\eta=y\,\mathrm dy-x\,\mathrm dx=\mathrm d(\frac12(y^2-x^2))$ 也闭，故 $\eta$ 调和。在复坐标内
$$
\eta+i\star\eta=(y-ix)\,\mathrm dz=-iz\,\mathrm dz
$$
确为全纯。另一形式 $\theta=\mathrm d(\frac12(x^2+y^2))$ 同样恰当，但 $\star\theta=x\,\mathrm dy-y\,\mathrm dx$，它的外微分为 $2\,\mathrm dx\wedge\mathrm dy\ne0$；等价地 $\delta\theta=-2/\varrho$，仍不为零。故它不调和，$\theta+i\star\theta=(x-iy)\mathrm dz=\bar z\,\mathrm dz$ 也不全纯。局部的恰当性只控制闭方程，不自动控制余闭方程。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 题解。** 写 $\tau=u+iv$，$v>0$。有 $x=s+ut,y=vt$，所以 $\mathrm dt=\mathrm dy/v$、$\mathrm ds=\mathrm dx-(u/v)\mathrm dy$。实形式
$$
A\,\mathrm ds+B\,\mathrm dt
=A\,\mathrm dx+\frac{B-uA}{v}\,\mathrm dy
$$
具有指定周期；它系数常值，且 (9.1) 不依赖共形因子，所以它和它的 $\star$ 都闭。由定理 9.2，它就是唯一调和代表。每一点能量密度相对于 $\mathrm dx\,\mathrm dy$ 恰为 $A^2+((B-uA)/v)^2$，因为内积和体积中的共形因子抵消。基本平行四边形的坐标面积为 $v$，所以能量是
$$
v A^2+\frac{(B-uA)^2}{v}.
$$
题中 $v=2,u=1/2,A=2,B=3$，在 $\mathrm dx,\mathrm dy$ 中的系数为 $(2,1)$，读出能量 $2(4+1)=10$。整个计算既确定了能量，也给出了为什么任意共形因子下仍得到同一结果。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 题解。** 用调和性和分部积分，$\int\langle\eta,\mathrm du\rangle\mathrm dV=\int u\delta\eta\,\mathrm dV=0$，所以能量之差只是 $\|\mathrm du\|_2^2$。在二维中该能量不受共形缩放影响，可用复坐标里的平直度量。因 $z=s+iat$，度量写成 $\mathrm ds^2+a^2\mathrm dt^2$，体积为 $a\,\mathrm ds\,\mathrm dt$。故
$$
\|\mathrm du\|_2^2
=4\pi^2\int_{[0,1]^2}\bigl(\cos^2(2\pi s)+a^{-2}\cos^2(2\pi t)\bigr)a\,\mathrm ds\,\mathrm dt
=2\pi^2(a+a^{-1}).
$$
两个余弦平方在各自的一整周期内均值为 $1/2$。交叉能量已经因调和性为零，所以不需要代入 $\eta$ 的周期数值。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 题解。** 原微分在新环路上的周期为 $m+n\tau$ 与 $p+q\tau$。$m+n\tau\ne0$，因为 $\tau$ 非实且 $m,n$ 不同时为零。将原微分除以 $m+n\tau$ 归一，得到
$$
\tau'=\frac{p+q\tau}{m+n\tau},\qquad
\operatorname{Im}\tau'=\frac{(mq-np)\operatorname{Im}\tau}{|m+n\tau|^2}
=\frac{\operatorname{Im}\tau}{|m+n\tau|^2}.
$$
中间等式可把分子分母同乘 $m+n\bar\tau$ 后取虚部核对。对 $(a',b')=(b,-a)$，有 $(m,n,p,q)=(0,1,-1,0)$，故 $\tau'=-1/\tau$、$\operatorname{Im}\tau'=\operatorname{Im}\tau/|\tau|^2>0$，正性不会因这个有向换基而变号。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 题解。** 令 $v=X+iY$，$X,Y$ 实。全纯组合的 $A,B$ 周期分别是 $v,\Pi v$，取实部以后为 $X,\ PX-QY$。因此必须有
$$
X=A,\qquad Y=Q^{-1}(PA-B),\qquad
v=A+iQ^{-1}(PA-B).
$$
因 $Q$ 正定可逆，这个系数唯一。用 (8.4) 与 (9.5)，实调和代表的能量为
$$
\overline v^{\mathsf T}Qv
=A^{\mathsf T}QA+Y^{\mathsf T}QY
=A^{\mathsf T}QA+(PA-B)^{\mathsf T}Q^{-1}(PA-B).
$$
交叉项消失是因为 $Q$ 对称。题中 $PA-B=(0,-1/2)^{\mathsf T}$，$Q^{-1}=\tfrac13\left(\begin{smallmatrix}2&-1\\-1&2\end{smallmatrix}\right)$，故 $Y=(1/6,-1/3)^{\mathsf T}$，能量 $2+1/6=13/6$。这是给定矩阵下的代数读数，与能否实现这组矩阵的几何问题分开。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**解。** 用光滑零平均的 Poisson 可解性，取 $v$ 使 $\Delta v=-2ih$；可以指定 $v$ 平均为零。按 (10.1)，$\partial\bar\partial v=(i/2)(-2ih)\,\mathrm dV=\beta$。取 $\alpha=-\partial v$，则
$$
\bar\partial\alpha=-\bar\partial\partial v=\partial\bar\partial v=\beta.
$$
两个负号一处来自选 $-\partial v$，另一处来自 $\partial\bar\partial$ 的反交换。若 $\int_Xh\,\mathrm dV\ne0$，任取一份光滑 $(1,0)$ 形式 $\alpha$，都有 $\int_X\bar\partial\alpha=\int_X\mathrm d\alpha=0$，不能等于 $\int_X\beta$。这个障碍与具体构造无关。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**解。** 从 $w=z(1+cz+O(z^2))$ 得
$$
w^{-2}=z^{-2}(1+cz+O(z^2))^{-2}=z^{-2}-2cz^{-1}+O(1).
$$
乘给定的微分后，$z^{-1}\,\mathrm dz$ 的系数为 $b-2ca$。反过来 $z=w-cw^2+O(w^3)$，所以 $\mathrm dz=(1-2cw+O(w^2))\,\mathrm dw$，原微分变成 $(a+(b-2ca)w+O(w^2))\,\mathrm dw$。同 $w^{-2}$ 相乘，留数仍为 $b-2ca$。函数主部中单独出现的负一次幂系数依图改变；几何上不变的是配上正确微分以后的留数。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**解。** 复环面的全纯微分为同一份全局 $\mathrm dz$ 的常数倍，在两个覆盖坐标中分别写作 $\mathrm dz,\mathrm dw$，系数均为 $1$。给定两份主部乘它后，两个留数为 $b,d$，其余两项分别是二次、三次负幂，对留数没有贡献。因此 (10.3) 恰为 $b+d=0$。在四个独立参数 $a,b,c,d$ 上这是一条非零线性约束，故可实现的主部子空间为三维。存在时两份解之差为无极点的全纯函数，因而是任意常数。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**解。** 两个规定留数是 $3,b$，由 (10.5) 必须有 $b=-3$。条件满足时取
$$
\omega=(z^{-2}+3z^{-1}-e)\,\mathrm dz.
$$
在有限的非零点没有极点；在 $0$ 处主部正合要求。换成 $z=w^{-1}$ 后，$\mathrm dz=-w^{-2}\,\mathrm dw$，故
$$
\omega=(e w^{-2}-3w^{-1}-1)\,\mathrm dw.
$$
在无穷远的负幂项也正合要求。尤其 $e$ 只设定二阶项，与总留数的约束无关。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**解。** 负幂和微分相乘所得留数是 $a v_j+b u_j$，因为只可能由 $z^{-2}$ 乘一次项，或由 $z^{-1}$ 乘常数项产生。对一个全纯微分基检验已经等价于对整个空间检验，因此条件为
$$
a v_j+b u_j=0 \qquad (1\le j\le g).
$$
两个列向量线性无关时，齐次系统只有 $a=b=0$。于是任何在 $p$ 最多二阶、其他处无极点的全局亚纯函数都没有主部，是无极点的全纯函数而只能为常数。两个独立约束把这两处可能的系数都压成了零。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**解。** $\deg D=3-1-1=1$，在球面 $g=0$，且 $\deg K=-2$。所以 $i(D)=\ell(K-D)=0$，由 (11.6) 得 $\ell(D)=2$。直接看，函数在整个有限平面没有极点，只允许在无穷远有不超过三阶的极点，因此是次数不超过三的多项式（减去无穷远主部对应的多项式后为球面全纯函数）。它在 $0,1$ 都消失，故可且仅可写成 $z(z-1)(a+bz)$。于是 $z(z-1),z^2(z-1)$ 构成一组基，与维数公式吻合。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**解。** 环面亏格为 $1$，$\deg D=2-1=1>2g-2=0$，由 (11.7) 得 $\ell(D)=1$。取一份例题 11.3 给出的 $F\in\mathcal L(2[p])$，它在 $p$ 真有二阶极点。不在 $p$ 的点 $q$ 可代入其有限值，故 $f=F-F(q)$ 在 $q$ 为零，其他限制也仍满足，给 $\mathcal L(D)$ 的非零元。减去常数只能改局部 Laurent 的常数项，二阶项系数不变；所以在 $p$ 仍为二阶极点。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**解。** 两个除子 $D,D-[p]$ 的次数分别为 $d,d-1$，在 $d\ge2g$ 时均大于 $2g-2$。故 (11.7) 给
$$
\ell(D)-\ell(D-[p])=1.
$$
取 $f\in\mathcal L(D)\setminus\mathcal L(D-[p])$。两份除子只在 $p$ 相差一，因此 $f$ 未通过的恰是 $\operatorname{ord}_p f\ge-D(p)+1$，而它又满足 $\operatorname{ord}_p f\ge-D(p)$。阶数是整数，故恰为 $-D(p)$。当 $D(p)<0$，这是一个阶数恰为 $-D(p)>0$ 的零点，不是极点；当 $D(p)=0$ 时则是 $f(p)\ne0$。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**解。** 对 $f\in\mathcal L(D)$，$z^{D(p)}f$ 在 $p$ 全纯。取其前两项给线性映射 $\mathcal L(D)\to\mathbb C^2$，其核恰为 $\mathcal L(D-2[p])$，因为两项同时为零等价于它比原来多消失两阶。$\deg(D-2[p])\ge2g-1>2g-2$；对 $D$ 和 $D-2[p]$ 用 (11.7)，两空间维数差为 $2$。故映射的像为全部 $\mathbb C^2$。两个不同点时，取两点的常数项也是到 $\mathbb C^2$ 的线性映射，此时核为 $\mathcal L(D-[p]-[q])$。该除子的次数同为 $\deg D-2$，完全相同的维数计算得满射。因此两份数据都可独立指定；换坐标可能变更这些数的表达，不改变满射性。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**解。** 若 $f\in\mathcal L(D)$ 非零，$\operatorname{div} f+D$ 是有效除子，而其次数为 $\deg D=0$，故每个系数都为零，得到 $\operatorname{div} f=-D$。因此 $D=\operatorname{div}(1/f)$。反过来若 $D=\operatorname{div}h$，则 $1/h$ 是所需非零函数。任意两份非零解有完全相同的除子，商无极点也无零点，因紧连通性是非零常数，所以只要存在解，空间维数恰为 $1$。若 $D$ 不是函数除子，则不存在非零解，维数为 $0$。由 (11.6)，$i(D)=\ell(D)+g-1$，两种情形分别为 $g$ 和 $g-1$。若 $g=0$，后一情形自然不会出现，因为维数不可能为负。

</div>

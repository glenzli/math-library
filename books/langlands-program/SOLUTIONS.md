# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解。** 三个右端 $-3,14,-1$ 模 $7$ 分别为 $4,0,6$。按 $x=0,1,\ldots,6$ 的次序，平方后的余数是 $0,1,4,2,2,4,1$。因此：

- $x^2\equiv-3\pmod7$ 的解是 $x\equiv2,5\pmod7$，所以 $\left(\frac{-3}{7}\right)=1$。
- $x^2\equiv14\pmod7$ 的解只有 $x\equiv0\pmod7$，所以 $\left(\frac{14}{7}\right)=0$。
- $x^2\equiv-1\pmod7$ 无解，因为平方余数中没有 $6$，所以 $\left(\frac{-1}{7}\right)=-1$。

前两个同余都有解，但第一个右端是非零平方类，第二个右端是零类。符号为 $1$ 要求右端既是平方类又非零。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解。** 模 $8$ 的偶数类不能有乘法逆元，因为偶数乘任何整数仍是偶数，不可能余 $1$。四个奇数类的平方为
$$
1^2\equiv3^2\equiv5^2\equiv7^2\equiv1\pmod8.
$$
这也表明四个奇数类都可逆，各自就是自己的逆元。因此 $U=\{\bar1,\bar3,\bar5,\bar7\}$。平方映射的像是 $\{\bar1\}$，核是整个 $U$。像只有一个元素，每个陪集也只有一个元素，因此像的指数为四。

按题意给出的记号，$\bar3$ 和 $\bar5$ 都记作 $-1$，但 $3\cdot5\equiv7\pmod8$，$\bar7$ 也记作 $-1$。乘积的记号不是 $(-1)(-1)=1$，所以不保持乘法。

命题 1.2 用到了模素数时两个非零类的乘积不能为零。模 $8$ 时，取 $x=\bar3$，则 $(x-\bar1)(x+\bar1)=\bar2\cdot\bar4=\bar0$，两个因子却都非零。于是从 $x^2=\bar1$ 不能推出 $x=\bar1$ 或 $x=\overline{-1}$。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解。** $11\equiv4\equiv2^2\pmod7$，所以 $\left(\frac{11}{7}\right)=1$。模 $11$ 的非零类恰是 $1,2,3,4,5$ 所代表的类及它们的相反数。相反数的平方相同，所以查这五个平方就够了：
$$
1^2\equiv1,\quad 2^2\equiv4,\quad 3^2\equiv9,\quad
4^2\equiv5,\quad 5^2\equiv3\pmod{11}.
$$
其中没有 $7$，因此 $\left(\frac{7}{11}\right)=-1$。乘积为 $-1$，与二次互反律右边的 $(-1)^{5\cdot3}=-1$ 一致。

模 $7$ 的非零平方只有 $1,2,4$，所以 $\left(\frac{3}{7}\right)=-1$，与 $\left(\frac{11}{7}\right)=1$ 不同。尽管 $3,11,7$ 除以 $4$ 都余 $3$，$11$ 是模 $7$ 的平方，$3$ 却不是。这个模 $4$ 条件确定的是两个方向的符号相反，并不确定哪一个方向取 $-1$。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解。** 恰有两个同态：恒等于 $1$ 的同态与 Legendre 特征标 $\chi_p$。前者保持乘法，后者由命题 1.3 知道是同态，且在非平方类上取 $-1$，故两者不同。

为证明没有遗漏，设 $\psi:G_p\to\{1,-1\}$ 是任意一个不恒等于 $1$ 的群同态。对每个 $x\in G_p$，有 $\psi(x^2)=\psi(x)^2=1$，所以 $\psi$ 在整个平方子群 $H_p$ 上取 $1$。取 $u$ 使 $\psi(u)=-1$，则 $u\notin H_p$。命题 1.2 表明其余元素全在陪集 $uH_p$ 中，而对每个 $h\in H_p$，
$$
\psi(uh)=\psi(u)\psi(h)=-1.
$$
因此 $\psi$ 在平方类和非平方类上的值都与 $\chi_p$ 相同。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解。** 设 $\eta$ 是只取值于 $\{1,-1\}$ 的一维复特征标。由乘法性，
$$
\eta(t)^3=\eta(t^3)=\eta(1)=1.
$$
在 $1,-1$ 中只有 $1$ 的立方等于 $1$。故 $\eta(t)=1$，并且 $\eta(t^2)=\eta(t)^2=1$，所以 $\eta$ 恒等于 $1$。

对于 $\chi(t^k)=\omega^k$，先检查同一群元素不会得到两个不同的值。若 $t^k=t^\ell$，则 $t^{k-\ell}=1$。将 $k-\ell$ 除以 $3$，余数只能是 $0$，因为 $t$ 和 $t^2$ 都不是单位元。因此 $3\mid k-\ell$，由 $\omega^3=1$ 得 $\omega^k=\omega^\ell$。再由
$$
\chi(t^kt^\ell)=\omega^{k+\ell}=\omega^k\omega^\ell
$$
可知 $\chi$ 保持乘法。它的值都是非零复数，因而是一维复特征标；又因 $\chi(t)=\omega\ne1$，它不恒等于 $1$。这说明一维复特征标并不都只取正负两个值。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 的解答。** 依次记三条边为 $E_1,E_2,E_3$，相应基向量为 $f_1,f_2,f_3$。旋转 $r$ 把 $E_1$ 送到 $E_2$，把 $E_2$ 送到 $E_3$，把 $E_3$ 送回 $E_1$。反射 $s$ 交换顶点 $2,3$，所以交换 $E_1,E_3$ 而固定 $E_2$。按列写出这些基向量的像，得到
$$
P_Y(r)=\begin{pmatrix}0&0&1\\1&0&0\\0&1&0\end{pmatrix},
\qquad
P_Y(s)=\begin{pmatrix}0&0&1\\0&1&0\\1&0&0\end{pmatrix}.
$$

把每个顶点配给它的对边，定义 $T(e_1)=f_2,\ T(e_2)=f_3,\ T(e_3)=f_1$。这是把一组基双射到另一组基的线性同构。记 $O(j)$ 为顶点 $j$ 的对边，则 $O(j)=X\setminus\{j\}$。由于每个 $g\in D_3$ 都置换 $X$，
$$
gO(j)=g(X\setminus\{j\})=X\setminus\{gj\}=O(gj).
$$
因此 $P_Y(g)T(e_j)$ 与 $TP(g)e_j$ 都是对边 $O(gj)$ 对应的基向量。等式在每个基向量上成立，故 $TP(g)=P_Y(g)T$ 对每个 $g$ 成立。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 的解答。** $au+bv$ 的坐标为 $(a,-a+b,-b)$。每个零和三元组都能且只能如此写出：第一个坐标确定 $a$，第三个坐标确定 $b$，第二个坐标由零和条件确定。因此 $(u,v)$ 确为 $U$ 的一组基。

在这组基下，
$$
\begin{aligned}
P(r)u&=v, & P(r)v&=-u-v,\\
P(s)u&=u+v, & P(s)v&=-v.
\end{aligned}
$$
所以 $r,s$ 的限制矩阵分别为
$$
\begin{pmatrix}0&-1\\1&-1\end{pmatrix},
\qquad
\begin{pmatrix}1&0\\1&-1\end{pmatrix}.
$$

若一条直线被 $s$ 保持，$s$ 在这条直线上就作用为某个标量 $\mu$。由 $s^2=1$，$\mu$ 只能是 $1$ 或 $-1$。对非零向量 $au+bv$，反射后的向量为 $au+(a-b)v$。令它等于原向量，得 $a=2b$；令它等于原向量的相反向量，得 $a=0$。故 $s$ 保持的直线恰为 $\mathbb C(2u+v)$ 和 $\mathbb C v$。

但 $P(r)(2u+v)=-u+v$ 不在第一条直线上，而 $P(r)v=-u-v$ 不在第二条直线上。于是 $U$ 中没有被整个群保持的一维子空间。若 $U$ 上的表示同构于两个一维表示的直和，取直和中的任一一维分量，经同构的逆映回 $U$，就会得到这样的子空间，矛盾。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 的解答。** 这些矩阵只依赖于 $i,j$ 的奇偶性，故在剩余类上有定义。它们的对角元都是 $\pm1$，所以可逆；在 $(0,0)$ 上都取 $I_2$。相加两个群元素时，指数相加，而 $(-1)^{m+n}=(-1)^m(-1)^n$。于是对应的对角元相乘，两者都满足表示的乘法律。

记 $a=(1,0),\ b=(0,1)$。则
$$
\rho(a)=\rho(b)=\sigma(b)=\operatorname{diag}(1,-1),
\qquad
\sigma(a)=\operatorname{diag}(-1,1).
$$
在 $a$ 上，交换两个基向量就使两矩阵相似；在 $b$ 上，两矩阵已经相同。然而在 $a+b=(1,1)$ 上，
$$
\rho(a+b)=I_2,\qquad \sigma(a+b)=-I_2.
$$
它们的迹分别为 $2$ 和 $-2$。由同构表示的迹特征标相同可知，$\rho$ 与 $\sigma$ 不同构。分别在生成元上找到的相似变换，不能代替一个同时适用于两个生成元的同构。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 的解答。** 一维特征标由它在 $t$ 上的取值 $\zeta$ 决定。因为 $t^4=1$，必须有 $\zeta^4=1$，即 $\zeta\in\{1,\mathrm i,-1,-\mathrm i\}$。反过来，每个这样的 $\zeta$ 都给出特征标 $\lambda_\zeta(t^k)=\zeta^k$：取值不依赖于指数的模 $4$ 代表元，且指数相加对应取值相乘。

记顶点集为 $X=\{0,1,2,3\}$。对每个 $\zeta$ 取
$$
w_\zeta=\sum_{j=0}^3\zeta^{-j}e_j.
$$
由 $P_X(t)e_j=e_{j+1}$，把求和指标换为 $j+1$，并用 $\zeta^4=1$ 处理绕回 $0$ 的一项，得到 $P_X(t)w_\zeta=\zeta w_\zeta$。因此每条 $\mathbb Cw_\zeta$ 都是群的不变直线，其上的特征标为 $\lambda_\zeta$。

在使 $e_0,e_1,e_2,e_3$ 成为标准正交基的复内积下，$w_\zeta$ 的平方范数是 $4$；而对不同的 $\zeta,\eta$，
$$
\langle w_\zeta,w_\eta\rangle
=\sum_{j=0}^3(\zeta/\eta)^j=0.
$$
最后一个等式来自几何级数：公比不为 $1$，但其四次方为 $1$。这四个非零且两两正交的向量构成一组基，因而给出四个一维表示的直和。

由直和的可加性，
$$
\chi_{P_X}(t^k)=\sum_{\zeta\in\{1,\mathrm i,-1,-\mathrm i\}}\zeta^k
=\begin{cases}
4,&4\mid k,\\
0,&4\nmid k.
\end{cases}
$$
当 $4\nmid k$ 时，和式是以 $\mathrm i^k\ne1$ 为公比的四项几何级数。这个结果也与固定点计数一致：恒等旋转固定四个顶点，其他旋转把每个顶点送到不同的顶点。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 的解答。** 记全体不动向量所成的子空间为
$$
V_X^G=\{v\in V_X:P_X(h)v=v\text{ 对所有 }h\in G\}.
$$
对任意 $h\in G$，左乘 $h$ 是 $G$ 上的双射，所以
$$
P_X(h)M=\frac1{|G|}\sum_{g\in G}P_X(hg)=M.
$$
这说明 $Mv$ 总在 $V_X^G$ 中。若 $v\in V_X^G$，则定义 $Mv$ 的平均值中每一项都是 $v$，故 $Mv=v$。因此 $\operatorname{im}M=V_X^G$，而且 $M^2v=Mv$ 对每个 $v$ 成立。

由于 $M^2=M$，任意向量可写为 $v=Mv+(v-Mv)$，前一项在像中，后一项在核中。两者交集为零，因为 $M$ 在像上是恒等映射、在核上是零映射。在由像和核的基拼成的基下，$M$ 的迹就是 $\dim V_X^G$。

向量 $\sum_x a_x e_x$ 被所有 $P_X(g)$ 固定，当且仅当对每个 $g,x$ 都有 $a_{gx}=a_x$，也就是系数在每个轨道上为常数。若 $y\in Gx$，写 $y=gx$，则 $Gy=Gx$，因为 $hg$ 随 $h$ 遍历 $G$。所以不同轨道互不相交，每个轨道可独立选取一个系数，$\dim V_X^G$ 就是轨道数。另一方面，由迹的线性及置换表示的固定点公式，
$$
\operatorname{tr}M=\frac1{|G|}\sum_{g\in G}\operatorname{tr}P_X(g)
=\frac1{|G|}\sum_{g\in G}\#\{x\in X:gx=x\}.
$$
这就证明了所求等式。

应用时，把 $X$ 换成所有染色组成的集合。变换 $g$ 将每个顶点的颜色随该顶点搬到它的像上，即将染色 $c$ 送到 $c\circ g^{-1}$；由于 $(gh)^{-1}=h^{-1}g^{-1}$，这是左作用。一个染色被 $g$ 固定，当且仅当顶点置换的每个轮换里的顶点颜色相同。恒等元固定 $2^3=8$ 种染色；两个非恒等旋转各固定 $2$ 种；三个反射各固定 $2^2=4$ 种，因为每个反射交换一对顶点并固定另一个顶点。因此染色的轨道数是
$$
\frac{8+2\cdot 2+3\cdot 4}{6}=4.
$$

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1**　记 $J(x,y)=(-y,x)$。有 $J^2=-I$ 和 $J^4=I$，所以指定 $\rho(t)=J$ 确实给出 $C_4$ 的表示。由于每个群元素都是 $t$ 的幂，一条直线是 $G$-不变的，当且仅当它对 $J$ 不变。

若非零向量 $(x,y)$ 张成这样的直线，则 $J(x,y)=\lambda(x,y)$。再作用一次 $J$，得到 $\lambda^2=-1$。第一坐标给出 $y=-\lambda x$，且 $x\ne0$，否则 $y$ 也为零。因此 $\lambda=i$ 时直线为 $\mathbb C(1,-i)$，$\lambda=-i$ 时直线为 $\mathbb C(1,i)$。代回 $J$ 的公式可核对，$t$ 在这两条直线上分别作用为乘 $i$ 和乘 $-i$。它们加上 $\{0\}$ 和 $\mathbb C^2$，就是全部不变子空间。

由于 $\rho(t^2)=-I$，每条直线都在 $\rho(t^2)$ 下不变。但 $J e_1=e_2$，所以 $\mathbb Ce_1$ 不是 $G$-不变的。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2**　矩阵相乘给出 $A_a^2=I$，故 $\rho(t)=A_a$ 给出一个表示。由命题 3.6，
$$
\langle v,w\rangle_G
=\tfrac12\bigl(w^*v+(A_aw)^*A_av\bigr)
=w^*\frac{I+A_a^*A_a}{2}v.
$$
因此
$$
H=\frac12\left(
I+\begin{pmatrix}1&a\\\overline a&1+|a|^2\end{pmatrix}
\right)
=\begin{pmatrix}1&a/2\\\overline a/2&1+|a|^2/2\end{pmatrix}.
$$
向量 $(x,y)$ 与 $W$ 正交，当且仅当 $\langle(x,y),e_1\rangle_G=x+(a/2)y=0$。所以
$$
W^{\perp_G}=\mathbb C(-a/2,1).
$$
确实，$A_a(-a/2,1)=(a/2,-1)=-(-a/2,1)$，这条直线不变。标准内积下的正交补是 $\mathbb Ce_2$，而 $A_ae_2=(a,-1)$，故它不变当且仅当 $a=0$。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3**　旋转 $r$ 使顶点按 $1\to2\to3\to4\to1$ 移动，反射 $s$ 固定 $1,3$，交换 $2,4$。按基向量的换位规则计算：
$$
\begin{array}{c|cccc}
 &u&v&p&q\\ \hline
\rho(r)&u&-v&q&-p\\
\rho(s)&u&v&p&-q
\end{array}
$$
记 $M=\operatorname{span}_{\mathbb C}\{p,q\}$。表中两个生成元都保持 $\mathbb Cu,\mathbb Cv,M$。它们在这三个子空间上的限制可逆，逆映射也保持各子空间，故由定义 3.1，三个子空间都对 $G$ 不变。

这四个向量在标准内积下两两正交：$u$ 与 $v$ 的内积为 $1-1+1-1=0$，$p$ 和 $q$ 的非零坐标位置不重合；而 $u,v$ 在每对相对顶点处的值相等，与 $p,q$ 在相对顶点处的相反值相乘求和便抵消。四个向量都非零，所以它们构成 $\mathbb C^4$ 的一组基，得到直和
$$
\mathbb C^4=\mathbb Cu\oplus\mathbb Cv\oplus M.
$$
前两块是一维的，因而不可约。在基 $p,q$ 下，$\rho(r)|_M$ 正是练习 3.1 的矩阵 $J$，所以对它不变的直线只有 $\mathbb C(p-iq)$ 和 $\mathbb C(p+iq)$。但 $\rho(s)$ 固定 $p$ 并把 $q$ 变成 $-q$，因而交换这两条直线。于是 $M$ 没有非零真不变子空间，也不可约。

由上表取迹，得到
$$
\begin{array}{c|cc}
 &r&s\\ \hline
\chi_{\mathbb Cu}&1&1\\
\chi_{\mathbb Cv}&-1&1\\
\chi_M&0&0
\end{array}
$$
作为核对，三块的迹相加，分别得到原表示在 $r,s$ 处的迹 $0,2$。这也正是它们各自固定的顶点数：置换矩阵只有在对应顶点固定时，对角元才为 $1$。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4**　这样的 $P$ 可以通过把 $W$ 的一组基扩充为 $V$ 的一组基来选取：保留 $W$ 的基向量，把其余基向量送到零。

由定义 3.1，每个 $\rho(g)$ 及其逆都保持 $W$。于是对任意 $v\in V$，$\rho(g)P\rho(g)^{-1}v$ 属于 $W$；若 $v=w\in W$，则 $P$ 在 $\rho(g)^{-1}w$ 上作用为恒等，故这一项等于 $w$。取平均，$\overline P$ 的像包含于 $W$，且它在 $W$ 上是恒等。因此 $\operatorname{im}\overline P=W$，它仍是到 $W$ 的投影。

对任意 $h\in G$，由表示的乘法关系，
$$
\rho(h)\overline P\rho(h)^{-1}
=\frac1{|G|}\sum_{g\in G}\rho(hg)P\rho(hg)^{-1}
=\overline P,
$$
最后一步用了左乘 $h$ 是 $G$ 上的双射。因此 $\overline P$ 与 $\rho(h)$ 交换。若 $v\in\ker\overline P$，则 $\overline P\rho(h)v=\rho(h)\overline Pv=0$，所以 $\ker\overline P$ 不变。

由于 $\overline P$ 在其像 $W$ 上是恒等，
$$
v=\overline Pv+(v-\overline Pv)
$$
的两项分别属于 $W$ 和 $\ker\overline P$。交集为零，因为 $W$ 中被 $\overline P$ 送到零的向量只能是零。于是 $V=W\oplus\ker\overline P$。

不变补空间不一定唯一。例如令二阶群的非单位元在 $\mathbb C^2$ 上作用为 $-I$，则每条直线都不变。对 $W=\mathbb Ce_1$，$\mathbb Ce_2$ 和 $\mathbb C(e_1+e_2)$ 都是不变补空间，且它们不同。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5**　设 $(V,\rho)$ 是一个不可约表示，因此 $V\ne0$。任取 $g\in G$。由于 $\rho(g)$ 的特征多项式是正次数的复系数多项式，由代数基本定理，它有根 $\lambda$。相应的特征空间 $E=\ker(\rho(g)-\lambda I)$ 非零。对任意 $h\in G$ 和 $v\in E$，因为 $gh=hg$，
$$
\rho(g)\rho(h)v=\rho(h)\rho(g)v=\lambda\rho(h)v.
$$
所以 $\rho(h)v\in E$，即 $E$ 是不变子空间。由定义 3.3，只能有 $E=V$，于是 $\rho(g)=\lambda I$。由于 $g$ 是任取的，每个群元素都作用为数量乘法。如果 $\dim V>1$，任取一条直线就是非零真不变子空间，与不可约矛盾。因此 $\dim V=1$。

现在对任意有限维复表示固定一个 $G$-不变的 Hermitian 内积。由推论 3.8，空间是两两正交的不可约子空间的直和；刚才已经证明每一块都是一维的。从每一块取一个单位向量，就得到一组标准正交基。每个 $\rho(g)$ 都把每个基向量送到它自身的倍数，因此在这一组基下，所有矩阵都为对角矩阵。零空间对应空基。

在实数域上，第一个结论不成立。练习 3.1 的 $J(x,y)=(-y,x)$ 也给出 $C_4$ 在 $\mathbb R^2$ 上的表示，因为 $J^4=I$。若有一条不变实直线，则 $J$ 在其上作用为乘某个实数 $\lambda$；由 $J^2=-I$ 得 $\lambda^2=-1$，不可能。所以这个二维实表示不可约。复数情形中取到特征值的那一步，在实数域上不能照搬。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 题解。** 记 $D=\operatorname{diag}(1,-1)$。因为 $s^{-1}=s$，$s$ 的作用是 $T\mapsto DTD$。因此
$$
T=\begin{pmatrix}a&b\\c&d\end{pmatrix}
\quad\Longrightarrow\quad
DTD=\begin{pmatrix}a&-b\\-c&d\end{pmatrix},
\qquad
P(T)=\tfrac12(T+DTD)=\begin{pmatrix}a&0\\0&d\end{pmatrix}.
$$
引理 4.6 说明平均投影的像是固定子空间；而 $DTD=T$ 等价于 $DT=TD$，正是对生成元 $s$ 的交错条件。所以 $\operatorname{End}_{C_2}(V)$ 是由所有对角矩阵组成的二维空间。其中 $\operatorname{diag}(1,0)$ 不是恒等映射的倍数。这不违反引理 4.2，因为第一条坐标轴是非零真不变子空间，$V$ 并不可约。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 题解。** 因为 $\omega^3=1$，$\omega^{jk}$ 只依赖于 $k$ 模 $3$ 的余数，且 $\omega^{j(k+t)}=\omega^{jk}\omega^{jt}$。所以让 $r^k$ 在 $\mathbb C$ 上按 $\omega^{jk}$ 数乘，确实得到一维表示，其迹就是 $\eta_j(r^k)$。按定义 4.4，
$$
\langle\eta_j,\eta_\ell\rangle_{C_3}
=\tfrac13\sum_{k=0}^2\omega^{(j-\ell)k}.
$$
若 $j=\ell$，三项都是 $1$。否则 $q=\omega^{j-\ell}$ 满足 $q^3=1$ 且 $q\ne1$，由 $(1-q)(1+q+q^2)=1-q^3=0$，三项之和为零。因此自内积为 $1$，不同特征标的内积为 $0$。

去掉共轭后，指数中的差变成和。于是
$$
B(\eta_1,\eta_2)=\tfrac13\sum_{k=0}^2\omega^{3k}=1,
\qquad
B(\eta_1,\eta_1)=\tfrac13\sum_{k=0}^2\omega^{2k}=0.
$$
$\eta_1,\eta_2$ 在 $r$ 上的值不同，对应的是不同构的一维表示。第一个结果说明它们在 $B$ 下不再正交；第二个结果说明非零函数 $\eta_1$ 与自己的配对可以为零，因而 $B$ 不正定。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 题解。** 命题 4.7 证明中的逐元迹公式给出
$$
\chi_E(g)=\chi_U(g)\chi_U(g^{-1})=|\chi_U(g)|^2,
$$
其中最后一步用命题 4.5。因此 $\chi_E$ 在 $1_{D_3},r,s$ 上依次为 $4,1,0$。按推论 4.9 与例题 4.10 的类大小，$L_+,L_-$ 的重数都是 $(4+2)/6=1$，而 $U$ 的重数是
$$
\frac{4\cdot2+2\cdot1\cdot(-1)+3\cdot0\cdot0}{6}=1.
$$
例题 4.10 已列尽不可约类型，所以 $E\simeq_{D_3} L_+\oplus L_-\oplus U$。

一个 $T$ 在此作用下被每个 $g$ 固定，当且仅当它与每个 $\rho_U(g)$ 交换。所以 $E^{D_3}=\operatorname{End}_{D_3}(U)$。因为 $U$ 是复有限维不可约表示，引理 4.2 给出 $E^{D_3}=\{\lambda I_U:\lambda\in\mathbb C\}$。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 题解。** 若 $S:X\to Y$ 是 $G$-同构，则对每个 $g\in G$，$\rho_Y(g)=S\rho_X(g)S^{-1}$。取迹得 $\chi_X(g)=\chi_Y(g)$。

反之，假设 $\chi_X=\chi_Y$。由第三章的完全可约性，有限群 $G$ 的复有限维表示 $X,Y$ 都可写成不可约子表示的有限直和，零空间用空直和表示。对两份分解中出现的每一种不可约类型取一个代表 $V$。推论 4.9 给出它在两份分解中的重数分别为 $\langle\chi_X,\chi_V\rangle_G$ 和 $\langle\chi_Y,\chi_V\rangle_G$，两者相等。于是可以把两份分解的项按类型一一配对。对每一对选择一个 $G$-同构，再取这些同构的直和，就得到从 $X$ 到 $Y$ 的 $G$-同构。若两份分解都为空，则两者都是零表示，也同构。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 题解。** 单位元固定每个基向量，先作用 $h$ 再作用 $g$ 会把 $e_x$ 送到 $e_{ghx}$，所以给定公式确实定义了表示。每个 $g$ 都置换这组基，迹就是被固定的基向量个数。若 $gx=x$，右乘 $x^{-1}$ 得 $g=1_G$，因此
$$
\chi_R(g)=
\begin{cases}
|G|,&g=1_G,\\
0,&g\ne 1_G.
\end{cases}
$$
对任一复有限维不可约表示 $V$，推论 4.9 给出的重数是
$$
\langle\chi_R,\chi_V\rangle_G
=\frac{|G|\,\overline{\chi_V(1_G)}}{|G|}
=\dim_{\mathbb C}V,
$$
因为单位元在 $V$ 上的作用是恒等映射。这个重数为正，所以每种不可约类型都出现在 $R$ 的不可约直和分解中。$R$ 有限维，而每项至少一维，故只有有限多种类型。每一类对直和总维数的贡献是重数 $\dim_{\mathbb C}V$ 乘上每项的维数 $\dim_{\mathbb C}V$。加起来等于 $\dim_{\mathbb C}R=|G|$，即为所求。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1　解。** 由命题 5.4，$\chi_{r,s}(a,b)=(-1)^{ra}\omega^{sb}$，且每个角色恰好对应一对 $(r,s)$。因此全部取值为
$$
\begin{array}{c|rrrrrr}
 &(0,0)&(0,1)&(0,2)&(1,0)&(1,1)&(1,2)\\ \hline
\chi_{0,0}&1&1&1&1&1&1\\
\chi_{0,1}&1&\omega&\omega^2&1&\omega&\omega^2\\
\chi_{0,2}&1&\omega^2&\omega&1&\omega^2&\omega\\
\chi_{1,0}&1&1&1&-1&-1&-1\\
\chi_{1,1}&1&\omega&\omega^2&-1&-\omega&-\omega^2\\
\chi_{1,2}&1&\omega^2&\omega&-1&-\omega^2&-\omega
\end{array}
$$
在每个 $(a,b)$ 处，$\chi_{1,1}(a,b)\overline{\chi_{1,2}(a,b)}=\omega^{-b}$，与 $a$ 无关。于是
$$
\langle\chi_{1,1},\chi_{1,2}\rangle_G
=\frac{2}{6}(1+\omega^{-1}+\omega^{-2})=0.
$$
最后一个等号来自 $\omega^3=1$、$\omega\ne1$，故 $1+\omega+\omega^2=0$。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2　解。** $A$ 只交换前两个坐标，$B$ 只改变第三个坐标的符号，因此 $AB=BA$，且 $A^2=B^2=I$。所以 $A^aB^b$ 只依赖模 $2$ 的类，并且
$$
(A^aB^b)(A^{a'}B^{b'})=A^{a+a'}B^{b+b'}.
$$
这验证了表示的乘法条件。

按 $(0,0),(1,0),(0,1),(1,1)$ 排列，迹依次为 $3,1,1,-1$。其中 $A$ 和 $AB$ 在前两个坐标上都是交换，前两个对角系数均为 $0$；它们在第三个坐标上分别乘 $1$ 和 $-1$。由定理 5.8，
$$
m_{\chi_{r,s}}=\frac{3+(-1)^r+(-1)^s-(-1)^{r+s}}4.
$$
故 $m_{\chi_{0,0}}=m_{\chi_{1,0}}=m_{\chi_{0,1}}=1$，而 $m_{\chi_{1,1}}=0$。

同一定理的投影公式给出
$$
P_{\chi_{1,0}}=\tfrac14(I-A+B-AB)=\tfrac14(I-A)(I+B).
$$
作用于 $(x,y,z)$，结果是 $((x-y)/2,(y-x)/2,0)$。当 $x-y$ 取遍复数时，所得向量取遍 $\mathbb C(1,-1,0)$，这就是投影的像。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3　解。** 若 $f=\Theta_V$，则定理 5.8 给出 $\langle f,\alpha\rangle_G=\dim_{\mathbb C}V_\alpha$，一定是非负整数。反之，设每个 $c_\alpha=\langle f,\alpha\rangle_G$ 都是非负整数。取 $c_\alpha$ 份由 $\alpha$ 给出的一维表示，对所有 $\alpha$ 作直和。由命题 5.10，角色只有有限多个，而且所得表示的特征标 $\sum_\alpha c_\alpha\alpha$ 正好等于 $f$。若所有 $c_\alpha$ 都为零，取零空间上的表示。

在 $C_2$ 上，命题 5.4 给出两行 $(1,1)$ 与 $(1,-1)$。所给函数与这两行的内积分别为 $(2+1)/2=3/2$ 和 $(2-1)/2=1/2$，不满足整数条件，所以它不是表示的特征标。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4　解。** 直接计算得 $R^3=S^2=I$、$SRS^{-1}=R^{-1}$。因此
$$
(R^aS^b)(R^cS^d)=R^{a+(-1)^bc}S^{b+d},
\qquad
(R^aS^b)^{-1}=R^{-(-1)^ba}S^b.
$$
把两个指数分别模 $3$ 和模 $2$ 化简，乘积和逆元仍在 $H$ 中；$H$ 也含单位矩阵，所以它是有限群。由于 $R$ 的阶为 $3$，有 $R^{-1}\ne R$，故 $S$ 与 $R$ 不交换。

若有一条 $H$-不变直线，它首先必须在 $R$ 下不变，因而由一个 $R$ 的特征向量张成。$R$ 的两个特征值不同，故这样的直线只能是两条坐标轴之一，但 $S$ 交换这两条轴，不保留任何一条。于是这个二维复表示不可约。命题 5.2 中，正是交换律保证 $\rho(a)$ 与所有 $\rho(g)$ 交换，从而能对 $\rho(a)-\lambda I$ 使用 Schur 引理。在此表示中，取 $\rho(a)=R$，它就不与 $S$ 交换，所需的交织条件不成立。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5　解。** 在 $U_3$ 中，$[1]_3$ 和 $[2]_3$ 的平方都是 $[1]_3$。在 $U_7$ 中，每个非零元素与其相反数的平方相同，所以只需列出 $1,2,3$ 的平方，得到 $[1]_7,[4]_7,[2]_7$。因此
$$
\lambda_3([7]_3)=\lambda_3([1]_3)=1,
\qquad
\lambda_7([3]_7)=-1.
$$
两值相乘为 $-1$，等于第一章二次互反律在 $p=3,q=7$ 时给出的 $(-1)^{1\cdot3}$。

$\lambda_3$ 和 $\lambda_7$ 分别是两个因子的角色，故由命题 5.4，它们的积是直积群上的角色。积为 $1$ 恰在两个符号相同的时候发生。$U_3$ 中各有一个元素取正号和负号；$U_7$ 中各有三个。因此积取值为 $1$ 的元素有 $1\cdot3+1\cdot3=6$ 个。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 解答**　由定义 6.1，第 $n$ 位的配对满足 $i+j=n$、$i\ge-2$、$j\ge-1$。给定 $i$，$j=n-i$ 唯一确定，因此只需数满足 $-2\le i\le n+1$ 的整数。若 $n<-3$，没有这样的整数。若 $n\ge-3$，共有 $n+4$ 个，每个贡献 $1_k$。所以
$$
[t^n](fg)=
\begin{cases}
0,&n<-3,\\
(n+4)1_k,&n\ge-3,
\end{cases}
$$
其中 $(n+4)1_k$ 表示在 $k$ 中把 $1_k$ 相加 $n+4$ 次。第 $-3$ 位恰好有一份贡献，故 $\nu(fg)=-3$。

在 $\mathbb F_2$ 中，第 $n$ 位非零当且仅当 $n\ge-3$ 且 $n+4$ 为奇数。因此
$$
fg=\sum_{r\ge0}t^{2r-3}=t^{-3}+t^{-1}+t+t^3+\cdots .
$$

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解答**　由命题 6.5，任何可能值都不小于 $m$。对任意整数 $r>m$，取
$$
f=t^m,\qquad g=-t^m+t^r.
$$
两个最低次数都是 $m$，而 $f+g=t^r$，所以 $r$ 可以取到。取 $f=t^m$、$g=-t^m$，则还可以得到 $+\infty$。这两种构造适用于任何域。

剩下的是 $m$ 本身。若 $k$ 只有两个元素，唯一的非零元素是 $1$，其加法逆元也只能是 $1$。两个级数的第 $m$ 位都为 $1$，相加必为零，因此 $m$ 不可取。此时可能值是所有大于 $m$ 的整数及 $+\infty$。

若 $k$ 至少有三个元素，可以选 $b\in k$，使 $b\ne0$ 且 $b\ne-1$。取 $f=t^m$、$g=bt^m$，则 $f+g=(1+b)t^m$ 的最低次数为 $m$。此时可能值是所有不小于 $m$ 的整数及 $+\infty$。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解答**　在任意域上都有 $(1+t+t^2)(1-t)=1-t^3$。令 $H=\sum_{j\ge0}t^{3j}$，它属于 $k[[t]]$。按定义 6.1，$H-t^3H$ 的常数项为 $1$，而每个正的 $3$ 的倍数次项各出现一次正贡献和一次负贡献，其余次数没有贡献。故 $(1-t^3)H=1$。于是
$$
f\cdot t^2(1-t)H
=(1+t+t^2)(1-t)H=1.
$$
所求逆元为
$$
f^{-1}=\sum_{j\ge0}\bigl(t^{3j+2}-t^{3j+3}\bigr).
$$
两列指数互不重叠，最低次数为 $2$。因此这个逆元属于 $k[[t]]$，但它的常数项为零，由命题 6.7，它本身在 $k[[t]]$ 中不可逆。它在大域中的倒数 $f$ 含有负幂项，并不属于 $k[[t]]$。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 解答**　由定义 6.9，闭球的条件是 $\nu(x-a)\ge N$，开球的条件是 $\nu(x-a)>N$。因为赋值只取整数及 $+\infty$，后一个条件等价于 $\nu(x-a)\ge N+1$。对任意整数 $M$，$\nu(x-a)\ge M$ 表示 $x-a$ 在低于 $M$ 的所有位置上都为零；按定义 6.1，乘以 $t^{-M}$ 就得到一个形式幂级数，反过来也成立。所以闭球为 $a+t^Nk[[t]]$，开球为 $a+t^{N+1}k[[t]]$。例如 $a+t^N$ 在闭球内但不在开球内。

记 $R=\rho^N$。若 $d_\rho(a,b)\le R$，则对闭球内任意 $x$，命题 6.10 给出
$$
d_\rho(x,b)\le\max\{d_\rho(x,a),d_\rho(a,b)\}\le R.
$$
所以以 $a$ 为中心的闭球包含于以 $b$ 为中心的闭球。交换 $a,b$ 得到反向包含，故两球相同。若 $d_\rho(a,b)>R$ 而两个闭球有公共点 $x$，则同一不等式给出 $d_\rho(a,b)\le\max\{d_\rho(a,x),d_\rho(x,b)\}\le R$，矛盾。因此两球不相交。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 解答**　先在柯西条件中取 $\varepsilon=1$。存在正整数 $n_0$，使得对所有 $n\ge n_0$，$d_\rho(f_n,f_{n_0})<1$。由命题 6.10 取 $N=0$，这些级数的所有负指数系数都与 $f_{n_0}$ 的相同。给 $f_{n_0}$ 选一个不大于 $0$ 的指数下界 $L$，则对所有 $n\ge n_0$，$f_n$ 在指数 $i<L$ 上的系数都为零。这就是所需的共同下界。

对任意整数 $N$，柯西条件还给出一个尾段，其中任意两个级数的距离小于 $\rho^N$。由命题 6.10，这个尾段中的所有级数在每个 $i<N$ 的位置上都彼此相同。特别地，取 $N=i+1$，第 $i$ 位系数最终不再变化。记其最终值为 $a_i$。由于 $i<L$ 时 $a_i=0$，定义 6.1 保证 $f=\sum_{i\ge L}a_it^i$ 属于 $k((t))$。

给定 $\varepsilon>0$，取整数 $N$ 使 $\rho^N<\varepsilon$。在上面与 $N$ 对应的尾段中，每个 $i<N$ 的共同系数就是 $a_i$。因此同一个尾段内的每个 $f_n$ 都与 $f$ 在所有 $i<N$ 的位置上一致。命题 6.10 给出 $d_\rho(f_n,f)\le\rho^N<\varepsilon$，这就证明了收敛。

仅有逐系数的最终稳定还不够。例如令 $f_n=\sum_{j=1}^n t^{-j}$。每个负指数位置的系数最终都是 $1$，其余位置始终为零。若序列收敛到某个 $f\in k((t))$，对每个整数 $i$，命题 6.10 取 $N=i+1$ 就迫使 $[t^i]f$ 等于该位的最终值。这样 $f$ 的每个负指数位置都非零，没有指数下界，与定义 6.1 矛盾。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 题解。** 若 $m>n$，则
$$
x_m-x_n=\sum_{j=n}^{m-1}t^{2j}.
$$
最低非零指数是 $2n$，故由定义 7.1，$d(x_m,x_n)=2^{-2n}$。令
$$
x=t^{-3}+\sum_{j=0}^{\infty}t^{2j}.
$$
它的指数有下界 $-3$，所以属于 $k((t))$。差 $x-x_n=\sum_{j=n}^{\infty}t^{2j}$ 的最低非零指数仍为 $2n$，故 $d(x_n,x)=2^{-2n}\to0$。按定义 7.4，$x$ 就是所求极限。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 题解。** 若 $(x_n)$ 是 Cauchy 序列，由定理 7.5，它收敛于某个 $x\in k((t))$。若 $x\ne0$，取 $r=v(x)$ 和 $a=[t^r]x\ne0$。收敛性保证从某项起 $d(x_n,x)<2^{-(r+1)}$。由引理 7.2 取门槛 $r+1$，这些 $x_n$ 的 $t^r$ 系数都是 $a$。由于每一项至多有一个非零系数，从这时起必有 $x_n=at^r$。若 $x=0$，则对任意整数 $R$，从某项起 $d(x_n,0)<2^{-R}$，由引理 7.2 得 $v(x_n)\ge R$。每个非零项的赋值就是它的指数，故满足第二种情形。

反过来，最终恒定的序列从恒定处起两两距离为零，所以是 Cauchy 序列。若是第二种情形，给定 $\varepsilon>0$，取 $R$ 使 $2^{-R}<\varepsilon$。从某项起，非零项的指数至少为 $R$，零项的距离本来就是零，故所有这些项都满足 $d(x_n,0)\le2^{-R}$。由式 (7.1)，这段尾部内任意两项的距离也至多为 $2^{-R}<\varepsilon$，所以序列是 Cauchy 序列。

对于 $x_n=t^{-n}$，每个固定指数至多在一项中出现，因此相应系数最终为零。但 $d(x_n,0)=2^n$，不趋于零。事实上，指数 $-n$ 也不满足第二种情形，且序列不最终恒定，所以它不是 Cauchy 序列。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 题解。** 固定 $R\in\mathbb Z$。若 $d(f,g)<2^{-R}$，则由引理 7.2，$f$ 和 $g$ 在所有 $j<R$ 处的系数相同。属于 $B_R$ 恰好表示这些系数全为零，所以此时 $f\in B_R$ 当且仅当 $g\in B_R$。因此以任一点为中心、半径为 $2^{-R}$ 的开球，要么全在 $B_R$ 内，要么全在它的补集内，取决于球心在哪一边。这证明了 $B_R$ 和它的补集都是开集，即 $B_R$ 既开又闭。

$B_R$ 中的 Cauchy 序列在限制距离和原距离下满足同一条件。定理 7.5 于是给出它在 $k((t))$ 中的极限。若极限不在 $B_R$ 中，以它为中心、半径为 $2^{-R}$ 的开球就与 $B_R$ 不交，这与序列最终进入该球矛盾。故极限在 $B_R$ 中，$B_R$ 完备。

取 $R=0$，有 $B_0=k[[t]]$。这是包含 $k[t]$ 的闭集，所以 $k[t]$ 的闭包包含在 $k[[t]]$ 中。反过来，由命题 7.9，对每个 $f\in k[[t]]$，其截断多项式 $P_N(f)$ 任意接近 $f$，故 $f$ 属于该闭包。因此 $k[t]$ 在 $k((t))$ 中的闭包恰为 $k[[t]]$。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 题解。** 固定 $N$，对 $M-N$ 归纳。当 $M=N+1$ 时，$s_M-s_N=u_M$，所求不等式是等式。若 $M>N+1$，由式 (7.1) 和归纳假设，
$$
\begin{aligned}
d(s_M,s_N)
&\le \max\{d(s_M,s_{M-1}),d(s_{M-1},s_N)\}\\
&\le \max\left\{d(u_M,0),\max_{N<j\le M-1}d(u_j,0)\right\}\\
&=\max_{N<j\le M}d(u_j,0).
\end{aligned}
$$
其中 $d(s_M,s_{M-1})=d(u_M,0)$ 来自定义 7.1。

若 $d(u_n,0)\to0$，给定 $\varepsilon>0$，选 $N_0$ 使每个 $j>N_0$ 都有 $d(u_j,0)<\varepsilon$。上式给出任意 $M>N\ge N_0$ 时 $d(s_M,s_N)<\varepsilon$；指标相同或次序反过来时，利用距离为零或对称性即可。因此部分和是 Cauchy 序列，由定理 7.5 收敛。反之，若 $s_N\to s$，则式 (7.1) 给出
$$
d(u_n,0)=d(s_n,s_{n-1})
\le\max\{d(s_n,s),d(s_{n-1},s)\}\longrightarrow0.
$$

对于任意固定的 $j$，由 $d(u_n,0)\to0$ 和引理 7.2（取门槛 $j+1$），从某项起都有 $[t^j]u_n=0$。所以 $[t^j]s_N$ 最终等于有限个非零的 $[t^j]u_n$ 之和；若没有非零项，该和为零。再由 $s_N\to s$ 和同一个引理，$[t^j]s_N$ 最终等于 $[t^j]s$。这就得到极限的系数。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 题解。** 若 $M>N\ge1$，则
$$
p_M-p_N=\sum_{h=N}^{M-1}(p_{h+1}-p_h)\in t^Nk[t],
$$
因为每个加数都是 $t^h$ 的多项式倍数，而 $h\ge N$。因此该差在所有 $j<N$ 处的系数为零，由引理 7.2 得 $d(p_M,p_N)\le2^{-N}$。给定 $\varepsilon>0$，选 $N_0$ 使 $2^{-N_0}<\varepsilon$，那么 $M>N\ge N_0$ 时距离小于 $\varepsilon$；再用对称性和对角线上的零距离，得到 $(p_N)$ 是 Cauchy 序列。由定理 7.5，它在 $k((t))$ 中有极限 $f$。对足够大的 $M$，有 $d(f,p_M)<1$。由引理 7.2 取门槛 $0$，$f$ 的所有负指数系数都和 $p_M$ 一样为零，所以 $f\in k[[t]]$。

固定 $N\ge1$，取充分大的 $M>N$，使 $d(f,p_M)\le2^{-N}$。用式 (7.1) 得
$$
d(f,p_N)\le\max\{d(f,p_M),d(p_M,p_N)\}\le2^{-N}.
$$
由命题 7.9，$P_N(f)=P_N(p_N)=p_N$，最后一个等号使用了 $p_N$ 只含指数小于 $N$ 的项。若 $g\in k[[t]]$ 也有相同的各次截断，则由命题 7.9，对每个 $N\ge1$ 都有 $d(f,g)\le2^{-N}$。故 $d(f,g)=0$，即 $f=g$。

最后，若 $p_N=P_N(f)$，由定义 7.8，
$$
p_{N+1}-p_N=([t^N]f)t^N\in t^Nk[t],
$$
所以相容条件确实是必要的。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 题解**

$\det A=2\cdot1-1\cdot1=1$。代入 $z=-1+2i$，得到
$$
Az=\frac{2(-1+2i)+1}{(-1+2i)+1}
=\frac{-1+4i}{2i}
=2+\frac i2.
$$
独立地，用命题 8.2，分母的模平方为 $|z+1|^2=|2i|^2=4$，所以 $\operatorname{Im}(Az)=2/4=1/2$，与直接计算一致。对实数 $t$，分母 $t+1$ 恰在 $t=-1$ 时为零；$A$ 的原分式在该点没有定义。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 题解**

按例题 8.7 中的矩阵相乘，得到
$$
U=\begin{pmatrix}0&-1\\1&1\end{pmatrix},\qquad
U^2=\begin{pmatrix}-1&-1\\1&0\end{pmatrix},\qquad
U^3=\begin{pmatrix}-1&0\\0&-1\end{pmatrix}=-I.
$$
由命题 8.5，复合 $m$ 次对应矩阵 $U^m$。由命题 8.6，$U^3$ 给出恒等映射，而 $U,U^2$ 都不等于 $I$ 或 $-I$，所以它们的映射都不是恒等映射。

对 $z\in\mathbb H$，有 $Uz=-1/(z+1)$，且 $z+1\ne0$。因此 $Uz=z$ 等价于 $z^2+z+1=0$。两个根是
$$
\frac{-1+i\sqrt3}{2},\qquad \frac{-1-i\sqrt3}{2}.
$$
只有第一个根属于 $\mathbb H$，所以它是唯一的不动点。复合三次才得到整个上半平面上的恒等映射，并不妨碍这个点在一次变换后就回到自身。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 题解**

先设 $g=\begin{pmatrix}a&b\\0&d\end{pmatrix}$，其中 $d>0$。行列式条件给出 $a=1/d$，于是
$$
gi=\frac{ai+b}{d}=\frac{b}{d}+\frac{i}{d^2}.
$$
要使它等于 $u+iv$，必须有 $b/d=u$ 和 $1/d^2=v$。由于 $v>0$ 且 $d>0$，这唯一确定了
$$
g_w=\begin{pmatrix}
\sqrt v & u/\sqrt v\\
0 & 1/\sqrt v
\end{pmatrix}.
$$
该矩阵行列式为 $1$，代入得到 $g_w i=u+iv$，所以这样的矩阵确实存在。

去掉对第二行的限制后，由命题 8.5，$gi=w$ 当且仅当 $(g_w^{-1}g)i=i$。设 $B=\begin{pmatrix}a&b\\c&d\end{pmatrix}\in\mathrm{SL}_2(\mathbb R)$。由命题 8.2，$ci+d\ne0$，所以 $Bi=i$ 等价于
$$
ai+b=i(ci+d)=-c+di.
$$
比较实部和虚部得 $b=-c$、$a=d$。行列式条件随即变成 $a^2+c^2=1$。反过来，满足这些条件的矩阵行列式为 $1$，且上式成立，因而固定 $i$。综上，所有把 $i$ 送到 $w$ 的矩阵恰为
$$
g=g_w\begin{pmatrix}p&-q\\q&p\end{pmatrix},
\qquad p,q\in\mathbb R,\quad p^2+q^2=1.
$$

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 题解**

写 $\gamma=\begin{pmatrix}a&b\\c&d\end{pmatrix}$。命题 8.2 给出
$$
\operatorname{Im}(\gamma z)=\frac{y}{(cx+d)^2+c^2y^2}.
$$
若 $c\ne0$，因 $c$ 是整数而有 $c^2\ge1$，故 $\operatorname{Im}(\gamma z)\le1/y<1$。所以在 $y>1$ 且 $\operatorname{Im}(\gamma z)>1$ 的条件下，必有 $c=0$。此时 $ad=1$，而 $a,d$ 为整数，故 $a=d=\varepsilon$，其中 $\varepsilon\in\{1,-1\}$。取 $n=\varepsilon b$，便有 $\gamma=\varepsilon\begin{pmatrix}1&n\\0&1\end{pmatrix}$。

反过来，任一这种矩阵的分式都是 $z+n$，虚部仍是 $y>1$。这证明了等价关系。若两处都允许取等号，例题 8.7 的 $S$ 和点 $z=i$ 给出反例：两边的虚部都等于 $1$，因为 $Si=i$，但 $S$ 的左下角为 $1$，不是所列的矩阵。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 题解**

先取 $\gamma=-I$。由命题 8.6，它固定 $\mathbb H$ 中的所有点，且它的第二行为 $(0,-1)$。所以式 (8.3) 对每个 $z\in\mathbb H$ 都给出
$$
f(z)=(-1)^k f(z).
$$
当 $k$ 为奇数时，右边是 $-f(z)$，故每个 $f(z)$ 都等于零。

再取 $\gamma=S$ 并代入 $z=i$。由例题 8.7，$Si=i$，而 $S$ 的第二行为 $(1,0)$，所以
$$
f(i)=i^k f(i).
$$
若 $k\equiv2\pmod4$，由 $i^4=1$ 得 $i^k=-1$，故 $f(i)=0$。这里 $S$ 在 $\mathbb H$ 中只固定 $i$，所以这一步直接限制的是 $f(i)$；第一步中的 $-I$ 则在每一点都给出对同一个函数值的限制。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1　解答。** 连用两次 $f(z+1)=-f(z)$，得 $f(z+2)=f(z)$。令 $h(\zeta)=f(2\zeta)$，则 $h$ 在 $\mathbb H$ 上全纯且有周期 $1$。由命题 9.3，存在唯一全纯函数 $U:D_1^\ast\to\mathbb C$，使 $h(\zeta)=U(e^{2\pi i\zeta})$。令 $\zeta=z/2$，得到 $f(z)=U(u(z))$。又因为 $u(z+1)=-u(z)$，
$$
U(-u(z))=f(z+1)=-f(z)=-U(u(z)).
$$
$u$ 满射到 $D_1^\ast$，所以 $U$ 是奇函数。若 $f$ 也能通过 $q$ 下降，则 $q(z+1)=q(z)$ 会给出 $f(z+1)=f(z)$。这和反号条件合起来只能给出 $f=0$；零函数确实可以下降。

在附加的有界条件下，若 $\Re\zeta\in[0,1]$ 且 $\Im\zeta>Y_0/2$，则 $|h(\zeta)|\le C$。对 $h$ 使用命题 9.6，得到 $U$ 在圆心的全纯延拓。奇性由连续性延续到圆心。比较 $U(-w)=-U(w)$ 两边的泰勒系数，每个偶数次系数（包括常数项）都为零。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2　解答。** 两个全纯函数的乘积全纯。对每个 $\gamma\in\Gamma$ 和 $z\in\mathbb H$，将两条变换律相乘得
$$
(fg)(\gamma z)=j(\gamma,z)^{k+\ell}(fg)(z).
$$
设 $F,G$ 分别为 $f,g$ 在 $q$ 坐标下的全纯延拓。由命题 9.3 的唯一下降，$fg$ 的下降函数在穿孔圆盘上等于 $FG$；后者已经在整个圆盘上全纯。因此 $fg$ 满足定义 9.8 的两项条件。

把 $F(w)$ 写成 $w^r A(w)$，把 $G(w)$ 写成 $w^s B(w)$，其中 $A(0)=a_r\ne0$、$B(0)=b_s\ne0$。于是
$$
F(w)G(w)=w^{r+s}A(w)B(w),\qquad A(0)B(0)=a_r b_s\ne0.
$$
所以乘积的首个非零项为 $a_r b_s q^{r+s}$，特别地，乘积不恒为零。按定义 9.8，它是尖点形式当且仅当 $r+s>0$。由于 $r,s$ 都是非负整数，这恰好等价于至少一个因子是尖点形式。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3　解答。** 令 $M=\lfloor\sigma\rfloor$。先设条件 1 成立。对任意整数 $m>M$，有 $m>\sigma$；用命题 9.6 证明中的系数积分式，对 $y>Y_0$ 得
$$
|a_{-m}|
\le\int_0^1 |f(x+iy)|e^{-2\pi m y}\,dx
\le C e^{-2\pi(m-\sigma)y}.
$$
令 $y\to+\infty$，得 $a_{-m}=0$。因此 $w^M F(w)$ 的 Laurent 展开没有负幂，剩下的幂级数给出圆心处的全纯延拓。

反过来，若 $H(w)=w^M F(w)$ 能在圆心全纯延拓，连续性保证 $H$ 在某个小圆盘内有界，设界为 $C$。取 $Y_0>0$ 充分大，使 $q(x+iy)$ 在 $y>Y_0$ 时落在这个小圆盘内。于是
$$
|f(x+iy)|\le C|q(x+iy)|^{-M}
=C e^{2\pi M y}\le C e^{2\pi\sigma y}.
$$
最后，若 $\sigma\ge1$，取 $f(z)=q(z)^{-M}$。它全纯且有周期 $1$，满足条件 1，而 $F(w)=w^{-M}$ 在圆心恰有 $M$ 阶极点，因为乘上 $w^M$ 后得到非零常数。故阶数上界不能降低。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4　解答。** 先设 $\gamma\in\Gamma$ 固定 $z_0\in\mathbb H$，令 $m$ 为 $f$ 在 $z_0$ 的零点阶数。由《复分析》第五章的零点分解与恒等定理，$f$ 不恒为零保证这个阶数有限，可在 $z_0$ 附近写成 $f(z)=(z-z_0)^m g(z)$，其中 $g(z_0)\ne0$。代入定义 9.2 的变换律，对靠近 $z_0$ 的 $z\ne z_0$ 除以 $(z-z_0)^m$，得
$$
\left(\frac{\gamma z-z_0}{z-z_0}\right)^m g(\gamma z)
=j(\gamma,z)^k g(z).
$$
令 $z\to z_0$ 并约去 $g(z_0)$，得到 $\gamma'(z_0)^m=j(\gamma,z_0)^k$。直接对分式求导，利用 $ad-bc=1$，有 $\gamma'(z_0)=j(\gamma,z_0)^{-2}$，所以
$$
j(\gamma,z_0)^{k+2m}=1.
$$

沿用[第八章](08_upper_half_plane_and_fractional_transformations.md)例题 8.7 与练习 8.2 的两个不动点。对于 $S$，有 $Si=i$，且 $j(S,i)=i$，其乘法阶为 $4$。故 $4$ 整除 $k+2m_i$，即 $m_i\equiv-k/2\pmod 2$。当 $k\equiv2\pmod4$ 时，$m_i$ 必为正奇数，故 $f(i)=0$。

对于 $ST=\begin{pmatrix}0&-1\\1&1\end{pmatrix}$，由 $\rho^2+\rho+1=0$ 得 $-1/(\rho+1)=\rho$。因子 $j(ST,\rho)=\rho+1=e^{\pi i/3}$ 的乘法阶为 $6$。故 $6$ 整除 $k+2m_\rho$，即 $m_\rho\equiv-k/2\pmod3$。当 $k\not\equiv0\pmod6$ 时，这个余数不为零，故 $f(\rho)=0$。余数为零时，相应的同余条件允许阶数为零，并不要求该点一定不消失。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5　解答。** 若 $m\ne0$，则 $mz+n$ 的虚部为 $m\Im z\ne0$；若 $m=0$，则 $n\ne0$。所以每一项都在 $\mathbb H$ 上全纯。

设 $K\subset\mathbb H$ 为非空紧集。取 $\eta>0$ 和 $L\ge0$，使 $z=x+iy\in K$ 时 $y\ge\eta$、$|x|\le L$。由 $n=(mx+n)-mx$ 可得
$$
m^2+n^2\le (1+2L^2)m^2+2(mx+n)^2
\le B\bigl((my)^2+(mx+n)^2\bigr)=B|mz+n|^2,
$$
其中 $B=\max\{2,(1+2L^2)/\eta^2\}$。因此各项的绝对值不超过 $B^2/(m^2+n^2)^2$。对正整数 $N$，满足 $\max(|m|,|n|)=N$ 的整点有 $(2N+1)^2-(2N-1)^2=8N$ 个，且各点满足 $m^2+n^2\ge N^2$。按层求和，控制尾项的是收敛级数 $8B^2\sum_{N\ge1}N^{-3}$ 的尾和。这就证明绝对收敛和在 $K$ 上的一致收敛。在 $\mathbb H$ 中任取一个闭圆盘。对级数的有限部分和用 Cauchy 积分公式，再利用圆周上的一致收敛取极限，内点的极限仍由圆周的 Cauchy 积分表示；在小于圆盘半径处可将 Cauchy 核展开成收敛幂级数（《复分析》第四章定理 4.3 的证明）。所以 $G_4$ 在 $\mathbb H$ 上全纯。

再取 $\gamma=\begin{pmatrix}a&b\\c&d\end{pmatrix}\in\Gamma$。因为
$$
m(\gamma z)+n=\frac{(ma+nc)z+(mb+nd)}{j(\gamma,z)},
$$
将 $G_4(\gamma z)$ 的每一项提出因子 $j(\gamma,z)^4$ 后，只是把指标 $(m,n)$ 换成 $(ma+nc,mb+nd)$。$\gamma$ 的逆仍是整数矩阵，所以这是非零整数对的双射。绝对收敛允许这样重排，得到 $G_4(\gamma z)=j(\gamma,z)^4G_4(z)$。

特别地，取 $\gamma=T$ 可知 $G_4$ 有周期 $1$。上面的估计在 $|x|\le1/2$、$y\ge1$ 时可统一取 $L=1/2$、$\eta=1$，所以级数的和在这个区域上有界。由周期性，$x\in[0,1]$、$y\ge1$ 时也有同一界。命题 9.6 因此给出在尖点处的全纯延拓。结合变换律，$G_4$ 是权 $4$ 模形式。

最后，在 $z=iy$ 上让 $y\to+\infty$。$m\ne0$ 的项逐项趋于零，$m=0$ 的项为 $n^{-4}$。当 $y\ge1$ 时，$|miy+n|^2\ge m^2+n^2$，故截去 $\max(|m|,|n|)>N$ 的尾和，误差统一不超过 $8\sum_{j>N}j^{-3}$。于是可以先对有限和取极限，再让 $N\to\infty$。由命题 9.6，这个极限就是常数项：
$$
a_0=\lim_{y\to+\infty}G_4(iy)=\sum_{n\ne0}n^{-4}
=2\sum_{n=1}^\infty n^{-4}>0.
$$
这个绝对收敛的和也可用 Parseval 恒等式（《Fourier 分析与调和分析》第三章，定理 3.7）求值。令 $g(x)=x^2$（$-\pi\le x\le\pi$）并周期延拓，两端同值使延拓连续。直接积分给出 $\widehat g(0)=\pi^2/3$；对 $n\ne0$，用偶性并在 $\int_0^\pi x^2\cos(nx)\,dx$ 中两次分部积分，得 $\widehat g(n)=2(-1)^n/n^2$。因此
$$
\frac{\pi^4}{5}=\frac1{2\pi}\int_{-\pi}^{\pi} x^4\,dx
=\frac{\pi^4}{9}+8\sum_{n=1}^\infty n^{-4}.
$$
故 $a_0=\pi^4/45$，特别地，$G_4$ 既非零也不是尖点形式。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**练习 10.1 题解。** 第一圈的四个轴上点为 $1,-1,i,-i$，每个点的四次幂倒数都是 $1$。另外四个点为 $\pm1\pm i$，每个点的四次幂都是 $-4$，所以
$$
P_{4,1}(i)=4+4(-1/4)=3.
$$
在第 $r$ 圈上，$|mi+n|=\sqrt{m^2+n^2}\ge r$。用命题 10.2 中每圈有 $8r$ 项的计数，得到
$$
\begin{aligned}
|G_4(i)-3|
&\le 8\sum_{r=2}^\infty r^{-3}\\
&\le 8\left(2^{-3}+\int_2^\infty t^{-3}\,dt\right)=2.
\end{aligned}
$$
第二步保留了 $r=2$ 的项，再用递减函数的积分控制 $r\ge3$ 的项。因此 $|G_4(i)|\ge 3-2=1$，特别地不为零。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**练习 10.2 题解。** 在任意非空紧集 $K\subset\mathbb H$ 上，取 $\eta=\min_{z\in K}\operatorname{Im}z>0$。由虚部估计 $|m|\eta\le|mz+n|$，有
$$
\left|\frac{-km}{(mz+n)^{k+1}}\right|
\le \frac{k}{\eta}|mz+n|^{-k}.
$$
右侧先在 $K$ 上取上确界再求和，由命题 10.2 可知所得和有限。这就证明了所需的一致绝对收敛。

为确认和式给出的确是导数，固定 $z_0\in\mathbb H$，取 $0<R<\operatorname{Im}z_0$。命题 10.4 的证明用 Cauchy 核给出了幂级数，第 $1$ 次项的系数就是导数。同样的系数公式也适用于有限和 $P_{k,N}$。利用命题 10.2 在圆周上的一致收敛，有
$$
\begin{aligned}
P_{k,N}'(z_0)
&=\frac{1}{2\pi i}\int_{|\xi-z_0|=R}
       \frac{P_{k,N}(\xi)}{(\xi-z_0)^2}\,d\xi\\
&\longrightarrow
\frac{1}{2\pi i}\int_{|\xi-z_0|=R}
       \frac{G_k(\xi)}{(\xi-z_0)^2}\,d\xi
=G_k'(z_0).
\end{aligned}
$$
另一方面，对有限和直接求导，$P_{k,N}'(z_0)$ 就是题给右侧在 $1\le r(m,n)\le N$ 上的部分和。取极限即得等式。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**练习 10.3 题解。** 取 $\gamma=\begin{pmatrix}0&-1\\1&1\end{pmatrix}$。它的行列式是 $1$，且它不同于 $\pm I$。由 $\rho^2+\rho+1=0$ 以及 $\rho+1\ne0$，得到
$$
\gamma\rho=-\frac1{\rho+1}=\rho.
$$
命题 10.7 给出 $G_k(\rho)=(\rho+1)^kG_k(\rho)$。因为 $\rho+1=\frac12+\frac{\sqrt3}{2}i=e^{\pi i/3}$ 的乘法阶为 $6$，当 $6\nmid k$ 时，乘子不为 $1$，只能有 $G_k(\rho)=0$。当 $6\mid k$ 时，等式变成 $G_k(\rho)=G_k(\rho)$，不再强制它为零。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**练习 10.4 题解。** 在格子 $\Lambda_z$ 中，第一个条件 $m$ 为偶数给出子格子 $\Lambda_{2z}$；第二个条件 $n$ 为偶数给出 $2\Lambda_{z/2}$。第三个条件等价于 $n=m+2b$，其中 $b\in\mathbb Z$，于是
$$
mz+n=m(z+1)+2b,
$$
给出的子格子是 $2\Lambda_{(z+1)/2}$。这三个子格子的格点和由命题 10.6 的缩放公式给出，恰好分别是题目左侧的三项。

在 $(m,n)$ 都为偶数时，三个条件都成立。其余三种奇偶组合中，恰好只有一个条件成立：一奇一偶时只有相应的偶数条件成立，两者都奇时只有同余条件成立。因此三项相加，相当于每个非零格点先算一次，再把 $2\Lambda_z$ 中的非零格点各多算两次。由命题 10.6，各格点和绝对收敛，这样按格点计数不会改变求和。故左侧为
$$
\mathcal G_k(\Lambda_z)+2\mathcal G_k(2\Lambda_z)
=G_k(z)+2\cdot 2^{-k}G_k(z),
$$
即所求右侧。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**练习 10.5 题解。** 对 $y>0$，例题 10.8 的反演等式给出
$$
(iy)^kG_k(iy)=G_k(i/y).
$$
当 $y\downarrow0$ 时，$i/y$ 的虚部趋于无穷，由命题 10.9，右侧趋于 $L_k$。

对固定的 $N$，在 $(iy)^kP_{k,N}(iy)$ 中，若 $n\ne0$，则分母 $(miy+n)^k$ 趋于非零数 $n^k$，乘有 $(iy)^k$ 的这一项趋于零；若 $n=0$，则 $m\ne0$，对应项恰为 $m^{-k}$。由于方框内只有有限项，且 $k$ 为偶数，
$$
\lim_{y\downarrow0}(iy)^kP_{k,N}(iy)=2\sum_{m=1}^N m^{-k}.
$$
两式相减得到
$$
\lim_{y\downarrow0}(iy)^k\bigl(G_k(iy)-P_{k,N}(iy)\bigr)
=2\sum_{m>N}m^{-k}>0.
$$
记这个正极限为 $c_N$。当 $y$ 充分小时，误差的模至少为 $c_N/(2y^k)$，因而在 $\mathbb H$ 上无界。命题 10.2 已给出逐点极限 $G_k$；但对每个 $N$，全域上的误差连有限上界都没有，所以不可能在全域一致收敛。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**练习 11.1 题解。** 在复数中，
$$
\frac{15+5i}{4+2i}=\frac{70-10i}{20}=\frac72-\frac12 i.
$$
实部、虚部都在舍入的分界处。例如取 $q=3$，则 $r=3-i$；取 $q=4-i$，则 $r=-3+i$。两者范数都是 $10$，小于 $\mathrm N(4+2i)=20$。

用第一个余数 $r$。它属于 $(\alpha,\beta)$，所以 $(r)\subseteq(\alpha,\beta)$。又有 $(3-i)(1+i)=4+2i$，故 $\beta\in(r)$，再由 $\alpha=3\beta+r$ 得 $\alpha\in(r)$。因此 $(\alpha,\beta)=(3-i)$，其范数由命题 11.5 得到 $10$。第二个余数恰为第一个的相反数，生成同一理想。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**练习 11.2 题解。** 模 $3$ 时，$X^2+1$ 在 $0,1,2$ 处分别取 $1,2,2$，没有根，故不可约。于是 $R/(3)\simeq\mathbb F_3[X]/(X^2+1)$ 是域，各类由 $a+bX$ 唯一表示，恰有 $3^2=9$ 个元素。

模 $5$ 时，根为 $2,-2$。定义
$$
R/(5)\longrightarrow\mathbb F_5\times\mathbb F_5,\qquad
a+bi\longmapsto(a+2b,a-2b).
$$
这是环同态，因为它的两个分量分别把 $i$ 代成平方为 $-1$ 的 $2$ 或 $-2$。给定 $(u,v)$，反解 $a=(u+v)/2,b=(u-v)/4$，所有运算都在 $\mathbb F_5$ 中，除数可逆。因此这是环同构。例如 $1+2i$ 映到 $(0,2)$。

模 $2$ 时，$1+i$ 的两个模 $2$ 坐标都是 $1$，所以类不为零，但 $(1+i)^2=2i$ 的类为零。故 $R/(2)$ 不是域，虽然它仍有 $2^2=4$ 个元素。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**练习 11.3 题解。** 分别按素数幂分解，再乘上定理 11.10 中从理想到有序对的因子 $4$：

| $n$ | 分解 | $r_2(n)$ | 两坐标的绝对值（不计次序） |
| --- | --- | --- | --- |
| $45$ | $3^2\cdot5$ | $4\cdot1\cdot2=8$ | $(3,6)$ |
| $50$ | $2\cdot5^2$ | $4\cdot1\cdot3=12$ | $(1,7),(5,5)$ |
| $65$ | $5\cdot 13$ | $4\cdot2\cdot2=16$ | $(1,8),(4,7)$ |
| $75$ | $3\cdot5^2$ | $0$ | 无 |

表中的非零坐标对逐个平方相加可核对。不同的正坐标各有八个有序带符号的版本，两个坐标相等时只有四个，已经达到各行的总数。$75$ 一行的零来自惰性素数 $3$ 的奇次幂。

设 $\mathfrak r=(1+i)$、$\mathfrak p=(2+i)$、$\mathfrak q=(2-i)$。范数为 $50$ 时，必须在 $2$ 处取一次 $\mathfrak r$，而在 $5$ 处把指数 $2$ 分给 $\mathfrak p,\mathfrak q$。恰有 $\mathfrak r\mathfrak p^2,\mathfrak r\mathfrak p\mathfrak q,\mathfrak r\mathfrak q^2$ 三种，可取生成元 $-1+7i,\,5+5i,\,7-i$，与表中两类坐标吻合。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**练习 11.4 题解。** 用 $(a,b)\mapsto(a-b,a+b)$，则新平方和为 $2(a^2+b^2)$。若 $x^2+y^2=2n$，由于每个整数的平方和自身奇偶性相同，$x,y$ 同奇或同偶。因此 $a=(x+y)/2$、$b=(y-x)/2$ 都是整数，这两个公式恰为逆映射。故 $r_2(2n)=r_2(n)$。

对 $p\equiv3\pmod4$，若 $p\mid a^2+b^2$ 但 $p\nmid b$，则模 $p$ 下 $(ab^{-1})^2=-1$，与引理 11.7 矛盾。于是 $p\mid b$，继而由 $a^2\equiv0\pmod p$ 得 $p\mid a$。每个表示 $p^2n$ 的整数对因此唯一写成 $(px,py)$，其中 $x^2+y^2=n$；反过来乘 $p$ 总能得到一个表示。若 $p\nmid n$，一个表示 $pn$ 的整数对也会让两个坐标都被 $p$ 整除，从而 $p^2\mid pn$，矛盾。这分别给出两个所求的计数。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**练习 11.5 题解。** 对 $\alpha=a+bi$，普通素数 $p$ 整除两个坐标，当且仅当 $\alpha=p\beta$ 对某个 $\beta\in R$ 成立。命题 11.4 因而允许逐个素数检查本原性：看 $(p)$ 分解中的各个素因子的幂是否全部出现在 $\alpha$ 的分解中。

- 在 $p\equiv3\pmod4$ 处，唯一的高斯素因子就是 $p$ 本身。若 $p\mid n$ 且存在表示，$p$ 的正次幂必出现在 $\alpha$ 中，故不存在本原表示。
- 在 $2$ 处，普通整数 $2$ 相差单位等于 $(1+i)^2$。所以本原表示要求 $1+i$ 的指数至多为 $1$，也就是 $4\nmid n$。
- 在 $p\equiv1\pmod4$ 处，设 $p=\pi\overline\pi$。普通整数 $p$ 整除 $\alpha$，当且仅当 $\pi,\overline\pi$ 都出现。所以对 $p^e\parallel n$ 且 $e\ge1$，要么把全部 $e$ 放给 $\pi$，要么全部放给 $\overline\pi$，恰有两种。

因此，若 $4\mid n$ 或有 $p\equiv3\pmod4$ 的素因子，答案是零；否则，令 $k$ 为 $n$ 中不同的 $1\bmod 4$ 素因子数，答案是 $4\cdot2^k$。这里每项选择确定一个理想，再取其四个相异的单位倍数；单位只交换或改变坐标的符号，不改变它们的最大公约数。$n=1,2$ 都有 $k=0$，分别由轴上坐标 $(\pm1,0),(0,\pm1)$ 和 $(\pm1,\pm1)$ 给出四种。$25$ 和 $50$ 都有 $k=1$，各有八种本原表示，分别来自 $(3,4)$ 和 $(1,7)$ 的符号、次序变化；$(5,0)$ 和 $(5,5)$ 给出的其余表示不本原。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 题解。** 将外部输入 12.5 中的变量换成 $z/4$，得到 $F(-1/z)=-(i/2)zF(z/4)$。因此
$$
(F|_1 S)(z)=z^{-1}F(-1/z)
=-\frac i2\left(1+4\sum_{n\ge1}A(n)Q^n\right),\qquad
Q=e^{2\pi i z/4}.
$$
常数项为 $-i/2$。直接相乘，
$$
ST^wS^{-1}=\begin{pmatrix}1&0\\-w&1\end{pmatrix}.
$$
它属于 $\Gamma_0(4)$ 当且仅当 $4\mid w$，故最小的正整数 $w$ 为 $4$。该矩阵的右下角为 $1$，所以用这一周期时并没有额外符号；$Q$ 正是相应坐标。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 题解。** $T^{-1}\gamma=\begin{pmatrix}-1&-1\\4&3\end{pmatrix}$，再左乘 $V$ 得 $\begin{pmatrix}-1&-1\\0&-1\end{pmatrix}=-T$。解回去得到 $\gamma=(-I)TV^{-1}T$。定理 12.6 的生成元计算给出 $F|_1T=F$、$F|_1V^{-1}=F$、$F|_1(-I)=-F$，所以 $F|_1\gamma=-F$，即
$$
F(\gamma z)=-(4z+3)F(z).
$$
右下角 $d=3$，$\chi_{-4}(3)=-1$，与这个符号一致。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 题解。** 固定素数 $p$，记 $b_e=A(p^e)$（$e\ge0$）以及 $b_{-1}=0$。由定理 12.7 的局部公式，
$$
\left(1-(1+\chi_{-4}(p))X+\chi_{-4}(p)X^2\right)\sum_{e\ge0}b_eX^e=1.
$$
比较 $X^{e+1}$ 的系数得到
$b_{e+1}+\chi_{-4}(p)b_{e-1}=(1+\chi_{-4}(p))b_e$。这同时适用于 $e=0$，因为此前规定了 $b_{-1}=0$。写 $n=p^e m$，其中 $p\nmid m$，利用定理 11.10 在不同素数处的乘积公式，把等式乘以 $A(m)$，就是题中的关系。

将 $F$ 的 $q$ 展开代入平移平均。级数在各点绝对收敛，且平均是有限和，故可逐项计算。对于指标 $k\ge1$，
$$
\frac1p\sum_{j=0}^{p-1}e^{2\pi i k(z+j)/p}
=e^{2\pi i kz/p}\,\frac1p\sum_{j=0}^{p-1}e^{2\pi i kj/p}.
$$
第二因子在 $p\mid k$ 时为 $1$，否则由有限几何级数公式为零。所以平均的 $q^n$ 项系数为 $4A(pn)$，$F(pz)$ 的该项系数为 $4A(n/p)$。系数关系给出题求等式的所有正次项。平均的常数项为 $1$，第一项的常数项为 $\chi_{-4}(p)$，总常数项也是 $(1+\chi_{-4}(p))F$ 的常数项。

当 $p=3$，$\chi_{-4}(p)=-1$，等式左边的两个函数项相消；这只说明题给的线性操作把 $F$ 送到零。$F$ 自己的常数项为 $1$，所以它不是零函数。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 题解。** 对实数 $s>1$，由 $x^{-s}$ 递减，积分比较得到
$$
\frac1{s-1}=\int_1^\infty x^{-s}\,dx\le\zeta(s)
\le 1+\int_1^\infty x^{-s}\,dx.
$$
乘以 $s-1$ 后令 $s\downarrow1$，得到极限 $1$。另一因子为
$$
L(s,\chi_{-4})=\sum_{k\ge0}(-1)^k(2k+1)^{-s}.
$$
对所有实数 $s\ge1$，从 $k=M$ 起的交错尾和的绝对值至多 $(2M+1)^{-s}\le(2M+1)^{-1}$，因此可以逐项令 $s\downarrow1$。要算极限，先在 $0\le x\le1$ 写有限几何和
$$
\sum_{k=0}^{M-1}(-1)^kx^{2k}
=\frac{1-(-x^2)^M}{1+x^2}.
$$
逐项积分后，右边与 $\int_0^1(1+x^2)^{-1}\,dx$ 的差的绝对值至多 $\int_0^1 x^{2M}\,dx=1/(2M+1)$。故极限是 $\arctan(1)=\pi/4$。由定理 12.7，两个极限相乘得到 $\lim_{s\downarrow1}(s-1)Z_R(s)=\pi/4$。

再乘完备化因子 $\pi^{-s}\Gamma(s)$。$\Gamma(s)$ 在实数 $s=1$ 处连续，因为对 $1/2\le s\le3/2$，其被积函数在 $0<u<1$ 可由 $u^{-1/2}$ 控制，在 $u\ge1$ 可由 $e^{-u}u^{1/2}$ 控制；又有 $\Gamma(1)=1$。所以 $(s-1)\Lambda_R(s)\to1/4$，与定理 12.10 的留数一致。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 题解。** 在定理 12.10 延拓公式中取 $s=1/2$，有理项等于 $-4$，两项幂都等于 $t^{-1/2}$，所以
$$
\Lambda_R(1/2)=-1+\frac12\int_1^\infty(\Phi(t)-1)t^{-1/2}\,dt.
$$
$t\ge1$ 时，$\theta(it/2)-1$ 严格为正，而且
$$
\theta(it/2)-1\le\frac{2e^{-\pi t}}{1-e^{-\pi t}}<3e^{-\pi t},
\qquad
\theta(it/2)+1<2+3/16<3.
$$
相乘得到 $0<\Phi(t)-1<9e^{-\pi t}$。再用 $t^{-1/2}\le1$，
$$
0<\int_1^\infty(\Phi(t)-1)t^{-1/2}\,dt
<\frac{9e^{-\pi}}{\pi}<\frac{3}{16}.
$$
从而 $-1<\Lambda_R(1/2)<0$。

这不与正被积函数矛盾：原本从 $0$ 到 $\infty$ 的 Mellin 积分只在 $\Re s>1$ 使用。事实上，对 $0<t\le1/2$，$\Phi(t)=t^{-1}\Phi(1/t)\ge1/t$，故在 $s=1/2$ 处原积分的小 $t$ 被积函数不小于 $\tfrac12 t^{-3/2}$，积分发散。我们求的是带有有理项的亚纯延拓，不是那个发散积分的值。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**练习 13.1 题解。** 当 $n=4$，正整数对 $(a,d)$ 可取 $(4,1),(2,2),(1,4)$，相应的 $b$ 分别取 $0$、$0,1$、$0,1,2,3$，一共有 $1+2+4=7$ 个代表。待化简矩阵的第一列为 $(6,4)$，最大公因子为 $2$，且 $6-4=2$。左乘
$$
\begin{pmatrix}1&-1\\-2&3\end{pmatrix}
\begin{pmatrix}6&5\\4&4\end{pmatrix}
=\begin{pmatrix}2&1\\0&2\end{pmatrix}.
$$
左乘矩阵的行列式为 $3-2=1$，而新右上角已经落在 $0\le b<2$ 的范围内。$2I$ 同样符合代表条件，对应 $(a,b,d)=(2,0,2)$，所以它在 $\mathcal R_4$ 中，且不是刚得到的代表。定义只要求行列式为 $4$，不要求矩阵各项互素。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**练习 13.2 题解。** 设 $a_m=[q^m]g$。权为 $4$ 时，$T_2$ 的第 $m$ 项系数为 $a_{2m}+8a_{m/2}$，奇数 $m$ 时第二项取零。对 $m=0$ 则两个下标均为 $0$。故系数依次为
$$
9,\quad 2,\quad 4+8=12,\quad 6,\quad 0+8\cdot2=16.
$$
虽然抽取偶数下标的操作没有 $a_8$ 可取，但第二个操作 $8V_2$ 把 $2q^2$ 送到 $16q^4$，所以第四次项仍然非零。这里是在形式级数上检验系数规则，没有要求 $g$ 满足模变换律。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**练习 13.3 题解。** 对任意素数 $p$，$V_p(q)=q^p$，所以 $U_pV_p(q)=q$。但 $U_p(q)=0$，因而 $V_pU_p(q)=0\ne q$。这两个操作确实不能颠倒。

记 $c=p^{k-1}$。对定理 13.8 依次取 $r=1,2$，得
$$
T_{p^2}=T_p^2-cI,\qquad
T_{p^3}=T_pT_{p^2}-cT_p=T_p^3-2cT_p.
$$
直接对 $q$，$T_pq=(U_p+cV_p)q=cq^p$，所以 $T_p^2q=cq+c^2q^{p^2}$。于是 $(T_p^2-cI)q=c^2q^{p^2}$。另一边按定义，$T_{p^2}$ 的抽取项 $U_p^2$ 与 $cV_pU_p$ 都将 $q$ 送到零，只剩 $c^2V_p^2q=c^2q^{p^2}$，与多项式一致。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**练习 13.4 题解。** 固定素数 $p$，写 $A_r=T_{p^r}$ 和 $c=p^{k-1}$。要证对 $0\le s\le r$ 有
$$
A_rA_s=\sum_{j=0}^s c^j A_{r+s-2j}.
$$
当 $s=0$，$A_0$ 是恒等算子；当 $s=1$，等式是 $A_1A_r=A_{r+1}+cA_{r-1}$ 与交换性。现在设 $s\ge1$、$s+1\le r$，且结论对 $s,s-1$ 成立。用 $A_{s+1}=A_1A_s-cA_{s-1}$，得到
$$
A_rA_{s+1}
=A_1\sum_{j=0}^{s}c^j A_{r+s-2j}
-\sum_{j=0}^{s-1}c^{j+1}A_{r+s-1-2j}.
$$
第一和里的下标 $r+s-2j\ge r-s\ge1$，因此可对每项应用 $A_1A_\ell=A_{\ell+1}+cA_{\ell-1}$。其中带 $cA_{\ell-1}$ 的部分前 $s$ 项与第二和抵消，只剩 $c^{s+1}A_{r-s-1}$。将其作为 $j=s+1$ 的项，便得到所求和式。这完成归纳；$r<s$ 的情形交换两因子。

对一般 $m,n$，写 $m=\prod p^{r_p}$、$n=\prod p^{s_p}$，按互素关系与交换性先在每个 $p$ 处相乘。每个局部和的指标 $0\le j_p\le\min(r_p,s_p)$，合在一起就是选 $d=\prod p^{j_p}$，且 $d\mid\gcd(m,n)$。权因子的积是 $d^{k-1}$，剩下的算子由互素关系合并为 $T_{mn/d^2}$。对于 $m=12,n=18$，$\gcd(m,n)=6$，四项为
$$
T_{216}+2^{k-1}T_{54}+3^{k-1}T_{24}+6^{k-1}T_6.
$$

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**练习 13.5 题解。** 固定素数 $p$，记 $c=p^{k-1}$。已知 $T_1G_k=G_k$、$T_pG_k=(1+c)G_k$。设 $T_{p^r}G_k=b_rG_k$，定理 13.8 保证可由前两个标量递推：$b_{r+1}=(1+c)b_r-cb_{r-1}$。从 $b_0=1,b_1=1+c$ 出发，直接代入表明 $b_r=\sum_{j=0}^r c^j$ 满足全部递推。于是 $T_{p^r}G_k=\left(\sum_{j=0}^r p^{j(k-1)}\right)G_k$。

对一般 $n$，互素关系使总特征值是这些素数幂处特征值的积；展开该积就是 $\sum_{d\mid n}d^{k-1}$。$n=1$ 时也成立。对 $k=6$、$n=12=2^2\cdot3$，算得
$$
(1+2^5+2^{10})(1+3^5)=1057\cdot244=257908.
$$

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**练习 14.1 题解。** 对该 $z$ 有 $|cz+d|^2=(2c/5+d)^2+c^2/100$。取 $(c,d)=(2,-1)$ 得 $|2z-1|^2=2/25=0.08$。若 $|c|\ge3$，后一项就至少是 $9/100>2/25$；若 $|c|=1$，选最近的整数 $d$，最小也为 $4/25+1/100=17/100$；若 $c=0$，互素性要求 $d=\pm1$，值是 $1$。对于 $|c|=2$，最小值恰由刚选的对或整体变号取得。所以 $2/25$ 确是平方模的最小值。

将 $(2,-1)$ 补成 $\gamma=\begin{pmatrix}-1&0\\2&-1\end{pmatrix}$ 的第二行，行列式为 $1$。计算
$$
\gamma z=-\frac{z}{2z-1}=\frac34+\frac54 i.
$$
再平移 $-1$ 得到 $w=-1/4+5i/4\in\mathcal F$。它的虚部为 $(1/10)/(2/25)=5/4$。由于前面已经将所有互素第二行的候选排除到这个最小值，虚部公式说明不会有更高的同轨点。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**练习 14.2 题解。** 在 $\Delta/q$ 的二次项中，只有 $(1-q)^{24}$ 的二次项和 $(1-q^2)^{24}$ 的首项变化有贡献。故
$$
\tau(3)=\binom{24}{2}-24=252.
$$
由于 $2,3$ 互素，$\tau(6)=\tau(2)\tau(3)=-24\cdot252=-6048$。而 $8$ 和 $9$ 都是素数幂，用命题 14.4 的递推：
$$
\begin{aligned}
\tau(8)&=\tau(2)\tau(4)-2^{11}\tau(2)
=(-24)(-1472)-2048(-24)=84480,\\
\tau(9)&=\tau(3)^2-3^{11}=63504-177147=-113643.
\end{aligned}
$$
$\tau(4)=-1472$ 已在例题 14.7 中以乘积和递推分别核对过。若误用互素乘法，就会漏掉以上两个素数幂公式中的减项。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**练习 14.3 题解。** 第十章命题 10.9 说明 $G_k$ 的常数项为正，因而 $G_k\ne0$。由上一章的特征值计算，它在所有 $T_n$ 下的特征值都是 $\sum_{d\mid n}d^{k-1}$。命题 14.4 保证它的 $q$ 系数非零，归一化后第 $n$ 个正次系数就等于对应特征值，恰为所求 $\sigma_{k-1}(n)$。

若 $\sigma=\Re s>k$，则 $\sigma-(k-1)>1$，从而
$$
\sum_{d,m\ge1}|d^{k-1}(dm)^{-s}|
=\zeta(\sigma-k+1)\zeta(\sigma)<\infty.
$$
可以将双重和按 $n=dm$ 重排，得到
$$
\sum_{n\ge1}\sigma_{k-1}(n)n^{-s}=\zeta(s-k+1)\zeta(s).
$$
再按素数展开两个绝对收敛的几何级数积，$p$ 处的因子是
$$
\frac1{(1-p^{-s})(1-p^{k-1}p^{-s})}.
$$
等价地，令 $X=p^{-s}$，局部的展开 $\sum_{r\ge0}\bigl(1+p^{k-1}+\cdots+p^{r(k-1)}\bigr)X^r$ 给出相同分母。

归一化不改变 $G_k$ 的常数项是否为零，因此它不是尖点形式。定理 14.9 使用的是尖点处指数衰减；这里函数趋于非零常数，直接作从 $1$ 到 $\infty$ 的 Mellin 积分，即使在实数 $s>k$ 时也发散。因而不能把那个整函数结论直接套用过来。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**练习 14.4 题解。** 令 $H(u)=\Lambda(f,k/2+u)$。定理 14.9 给出 $H(u)=\varepsilon H(-u)$，其中 $\varepsilon=(-1)^{k/2}$。令 $H(u)=\sum_{j\ge0}b_j u^j$，比较系数得 $b_j=\varepsilon(-1)^j b_j$。当 $\varepsilon=1$，奇次项消失；当 $\varepsilon=-1$，偶次项消失，尤其中心值为零。这个结论不以 $f$ 为特征形式为前提。

$\Delta G_6$ 的权为 $12+6=18$，其 $q$ 展开的常数项为零，故属于 $S_{18}$。这里 $\varepsilon=(-1)^9=-1$，从而 $\Lambda(\Delta G_6,9)=0$。

对 $\Delta$，符号为 $1$，只从函数方程不能判定中心值是否为零。但当 $t>0$，$q=e^{-2\pi t}$ 是介于 $0$ 与 $1$ 的实数，$\Delta(it)=q\prod_{m\ge1}(1-q^m)^{24}$ 严格为正：各因子为正，且由 14.3 节的对数估计知乘积极限不为零。故定理 14.9 在 $s=6$ 的延拓积分为
$$
\Lambda(\Delta,6)=2\int_1^\infty\Delta(it)t^5\,dt>0.
$$

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**练习 14.5 题解。** 记 $e_n=[q^n]E$、$h_n=[q^n]h$。两个加数的权同为 $12$，且 $e_1=\tau(1)=1$，所以 $h\in M_{12}$ 且 $h_1=1$。由互素乘法，$e_6=e_2e_3$、$\tau(6)=\tau(2)\tau(3)$。展开求差：
$$
\begin{aligned}
h_6-h_2h_3
&=\frac{e_2e_3+\tau(2)\tau(3)}2
-\frac{(e_2+\tau(2))(e_3+\tau(3))}{4}\\
&=\frac{(e_2-\tau(2))(e_3-\tau(3))}{4}.
\end{aligned}
$$
习题 14.3 给出 $e_2=1+2^{11}=2049$、$e_3=1+3^{11}=177148$，而 $\tau(2)=-24,\tau(3)=252$。两个差都非零，故 $h_6\ne h_2h_3$。若 $h$ 是 Hecke 特征形式，命题 14.4 会要求这个互素乘法式成立。因此 $h$ 不是特征形式。将首个正次系数调成 $1$ 只决定缩放，并不会使形式变成所有算子的共同特征向量。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**练习 15.1 题解。** 令 $\sigma=(123)$、$\tau=(12)$、$\zeta=e^{2\pi i/3}$。由命题 15.6 的循环计算，$\rho(\sigma)$ 在 $W$ 上有两个相异特征值 $\zeta,\zeta^2$，故 $W$ 分解为两条特征线，二者各自是 $\langle\sigma\rangle=A_3$ 的一维表示。若 $v$ 属于 $\zeta$ 的特征线，则由 $\tau\sigma\tau^{-1}=\sigma^{-1}$，
$$
\rho(\sigma)\rho(\tau)v=\rho(\tau)\rho(\sigma^{-1})v=\zeta^{-1}\rho(\tau)v.
$$
所以 $\rho(\tau)$ 交换两条特征线，二者没有一条对整个 $S_3$ 不变。若二维空间有非零真不变子空间，它必是一条 $\rho(\sigma)$ 的特征线，矛盾。因此对 $S_3$ 不可约。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**练习 15.2 题解。** 模 $3$ 时，每个剩余类满足 $x^3=x$，所以 $g(x)=-1\ne0$。三次式没有根即不可约，因子次数为 $3$，而局部因子为 $(1+X+X^2)^{-1}$。

模 $7$ 时，$g(5)\equiv0$，且
$$
g(T)=(T-5)(T^2+5T+3)\qquad\text{在 }\mathbb F_7[T]\text{ 中}.
$$
二次因子的判别式 $25-12$ 模 $7$ 等于 $6$，不在非零平方 $1,2,4$ 中，所以因子次数为 $1,2$，局部因子为 $(1-X^2)^{-1}$。

模 $59$ 时，$g(4)=59$。除以 $T-4$ 后的二次因子为 $T^2+4T+15$；有 $13+42\equiv-4$、$13\cdot42\equiv15\pmod {59}$，故
$$
g(T)=(T-4)(T-13)(T-42)\qquad\text{在 }\mathbb F_{59}[T]\text{ 中}.
$$
三个根互异，因子次数为 $1,1,1$，局部因子为 $(1-X)^{-2}$。各行的 $X$ 都指对应素数的 $p^{-s}$。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**练习 15.3 题解。** 在有限域的代数闭包中，$\mathbb F_{p^r}$ 恰为 $x\mapsto x^{p^r}$ 的不动点集。因此 $g$ 在这个域中的不同根数是算术 Frobenius 的 $r$ 次幂在三个根上固定的点数。置换矩阵的迹逐个计数固定的基向量，所以此数就是三维置换表示的迹。减去平凡直线的迹 $1$，得到 $\operatorname{tr}(\rho(\operatorname{Frob}_p)^r)=N_r-1$。

一个长度为 $d$ 的循环在第 $r$ 次迭代时，若 $d\mid r$ 就固定它的全部 $d$ 个点，否则不固定任何一点。故三种类型的 $(N_1,N_2,N_3)$ 依次是 $(3,3,3)$、$(1,3,1)$、$(0,0,3)$。特别地，模 $p$ 无根的情形，扩域到 $\mathbb F_{p^2}$ 仍不出现根，要到 $\mathbb F_{p^3}$ 才有三个。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**练习 15.4 题解。** 三维置换表示的行列式是置换符号，去掉行列式为 $1$ 的平凡直线不改变它，故 $\det\rho$ 即符号。命题 15.1 中的 $\delta$ 在置换下也乘同一符号。固定一个位于 $p$ 上方的素理想。因为 $\delta^2=-23$ 且 $p\ne23$，其剩余类 $\overline\delta$ 不为零，可以约去。Frobenius 在剩余域上为 $p$ 次幂映射，因而
$$
\det\rho(\operatorname{Frob}_p)\equiv
\overline\delta^{\,p-1}=(-23)^{(p-1)/2}\pmod p.
$$
对于奇素数 $p$，两个符号 $1,-1$ 模 $p$ 不同，且 Euler 判别法将右边识别为 Legendre 符号 $\left(\frac{-23}{p}\right)$。也可直接看出这一判别法：每个非零平方都由 Fermat 小定理满足 $x^{(p-1)/2}=1$，而由第一章的平方子群计数及多项式根数界，这些就是全部的根；其余非零类的该幂必是 $-1$，因为平方后为 $1$。

模 $5$ 有 $-23\equiv2$，模 $7$ 有 $-23\equiv5$，二者都不是相应有限域的平方，因此符号均为 $-1$。两处的 Frobenius 确实都是换位。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**练习 15.5 题解。** 模 $2,3$ 时，三次式都不可约，因此两处因子均为
$$
\frac1{1+X+X^2}=\frac{1-X}{1-X^3}=1-X+0X^2+X^3-X^4+\cdots.
$$
模 $5$ 时，因子为 $(1-X^2)^{-1}=1+0X+X^2+0X^3+\cdots$。绝对收敛域内展开乘积，某个 $n$ 的系数就是在各个 $p$ 处取指标 $v_p(n)$ 的系数相乘；这是由正整数的唯一素因数分解保证的。各个局部级数的绝对系数和也可以用 $\prod_p(1-p^{-\Re s})^{-2}$ 控制，所以逐项展开合法。于是

| $n$ | 局部系数的乘积 | $b_n$ |
| --- | --- | --- |
| $4=2^2$ | $0$（$2$ 处二次项） | $0$ |
| $6=2\cdot3$ | $(-1)(-1)$ | $1$ |
| $8=2^3$ | $1$ | $1$ |
| $9=3^2$ | $0$（$3$ 处二次项） | $0$ |
| $10=2\cdot5$ | $(-1)\cdot0$（$5$ 处一次项为零） | $0$ |
| $12=2^2\cdot3$ | $0\cdot(-1)$ | $0$ |
| $25=5^2$ | $1$ | $1$ |
| $27=3^3$ | $1$ | $1$ |

因此一个素数处的一次系数为零，不一定会使它的二次系数也为零；$5$ 与 $25$ 正好区分这两件事。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**练习 16.1 题解。** $N_{K/\mathbb Q}(\omega-2)=(-2)^2-2+6=8$，所以 $(\omega-2)$ 的素因子只能位于 $2$ 上方。命题 16.2 给出两条候选 $\mathfrak p,\overline{\mathfrak p}$，范数各为 $2$。在 $\mathfrak p$ 的商中 $\omega$ 化为 $0$，故 $\omega-2$ 化为 $0$；在 $\overline{\mathfrak p}$ 的商中 $\omega$ 化为 $1$，故 $\omega-2$ 化为 $1$。于是只有 $\mathfrak p$ 出现。若其指数为 $e$，范数给出 $2^e=8$，所以 $e=3$。这还给出了理想类 $[\mathfrak p]$ 的三次方为主类的具体生成元。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**练习 16.2 题解。** 对 $Q_0=(x+y/2)^2+23y^2/4$，若 $Q_0\le9$，则 $|y|\le1$。$y=0$ 时有值 $0,1,4,9$，非零值各有两个 $x$。$y=1$ 时，$x=0,-1$ 给出 $6$，$x=1,-2$ 给出 $8$，其余的值至少为 $12$；$y=-1$ 时将 $x$ 取反即得相同计数。所以保留到 $q^9$ 为
$$
\Theta_{Q_0}:\quad 1+2q+2q^4+4q^6+4q^8+2q^9.
$$

对 $Q_1=2(x+y/4)^2+23y^2/8$，若 $Q_1\le9$，则仍有 $|y|\le1$。$y=0$ 时，非零可取值为 $2,8$，各有两个 $x$。$y=1$ 时，$x=0,-1,1,-2$ 分别给出 $3,4,6,9$，其余的值至少为 $13$；$y=-1$ 同样按 $x$ 取反计数。所以
$$
\Theta_{Q_1}:\quad 1+2q^2+2q^3+2q^4+2q^6+2q^8+2q^9.
$$
差的一半为 $q-q^2-q^3+q^6+q^8$（只保留到 $q^9$）。上章在 $2,3$ 处的因子都展开为 $1-X+0X^2+X^3+\cdots$，所以两个一次幂的系数都为 $-1$，二次幂均为零，$6$ 的系数为 $(-1)(-1)=1$，而 $8$ 的系数为 $1$，全部一致。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**练习 16.3 题解。** 模 $5$ 时，$T^2-T+6$ 的判别式 $-23$ 化为 $2$，不为平方。因此 $\mathcal O_K/(5)$ 是五元域上的二次扩域，$(5)$ 是整数环中唯一位于 $5$ 上方的素理想，范数为 $25$。所以不存在范数为 $5$ 的理想，命题 16.3 给出 $a_5=0$。这是惰性情形，按定理 16.8，三次式的 Frobenius 类型为换位，因子次数为 $1,2$。

另一方面，
$$
N_{K/\mathbb Q}(5+2\omega)=25+10+6\cdot4=59.
$$
所以它生成一个范数为 $59$ 的素理想。模 $59$ 时，$T^2-T+6$ 有根（因为存在范数为 $59$ 的素理想），且判别式不为零，故有两个不同的根。两条素理想共轭；另一条是由 $5+2\overline\omega$ 生成的主理想。于是两条在命题 16.3 中都权重为 $1$，$a_{59}=2$。由定理 16.8，Frobenius 为恒等，预言三次式完全分裂，与习题 15.2 的三个根一致。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**练习 16.4 题解。** 令 $\mathfrak r=(\sqrt{-23})$，则 $(23)=\mathfrak r^2$、$N(\mathfrak r)=23$，且 $\mathfrak r$ 为主理想。映射
$$
\{J:N(J)=n\}\longrightarrow\{I:N(I)=23n\},\qquad J\longmapsto\mathfrak r J
$$
有逆映射 $I\longmapsto\mathfrak r^{-1}I$。这是因为每个范数被 $23$ 整除的整理想在素理想分解中含一因子 $\mathfrak r$，而这是 $23$ 上方唯一的素理想。该映射还保持理想类和 $\psi$ 的值，所以命题 16.3 给出 $a_{23n}=a_n$。

在 Artin 一侧，这个关系对应一次分母 $1-X$。一次意味着只在一维空间上计算，而非整个二维表示。原因恰是 $23$ 处的惯性群不平凡：换位固定一个方向、反转另一个方向，局部因子只在固定的那一维上取行列式。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**练习 16.5 题解。** 由命题 16.5 的计算，$Q_0^*,Q_1^*$ 各自只差整格点换元，因此
$$
F\!\left(-\frac1{23z}\right)=-i\sqrt{23}\,z\,F(z).
$$
取 $z=it/\sqrt{23}$，左边的自变量变成 $i/(t\sqrt{23})$，右边的乘子变成 $t$，所以 $\Phi(1/t)=t\Phi(t)$。

对 $\sigma=\Re s>1$，定理 16.8 的绝对收敛给出
$$
\sum_{n\ge1}|a_n|\int_0^\infty e^{-2\pi nt/\sqrt{23}}t^{\sigma-1}\,dt
=\left(\frac{\sqrt{23}}{2\pi}\right)^\sigma\Gamma(\sigma)\sum_{n\ge1}|a_n|n^{-\sigma}<\infty.
$$
所以在 $\int_0^\infty\Phi(t)t^{s-1}\,dt$ 中可以逐项积分；令 $u=2\pi nt/\sqrt{23}$，得到题设的 $\Lambda(F,s)$。将积分在 $t=1$ 切开，并对小 $t$ 部分作倒数代换，使用反演后得到
$$
\Lambda(F,s)=\int_1^\infty\Phi(t)(t^{s-1}+t^{-s})\,dt.
$$
尖点条件使 $\Phi(t)$ 在无穷处指数衰减。因此右边在 $s$ 的任意紧集上一致收敛，并作为有限区间全纯积分的局部一致极限而全纯，给出整函数。将 $s$ 换成 $1-s$ 只交换两项，故有函数方程。第十二章的高斯 theta 平方带有常数项，必须先减掉它；再反演时便出现需要单独积分的 $t^{-1}-1$。这里两个 theta 的常数项已经相消，没有这种附加项。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**解 17.1。** 先减去一，得到 $z_1=(-1+i)/4$，其实部已经在中央条带内，但 $|z_1|=\sqrt2/4<1$。接着
$$
Sz_1=-\frac4{-1+i}=2+2i.
$$
最后减去二，得到 $2i$。其虚部为正、实部的绝对值小于 $1/2$、模长大于一，故为严格内点。如果未经第一次平移便施 $S$，虚部仅为 $2/5$，低于 $mathcal F$ 的最低高度，之后再平移也无济于事。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**解 17.2。** 同时反号后令 $c>0$ 或 $(c,d)=(0,1)$。底行 $(0,1)$ 永远满足等式。由 $y\ge\sqrt3/2$，若 $c\ge2$ 则 $|cz+d|>1$，而 $c=1,|d|\ge2$ 时 $|x+d|\ge3/2$。对剩余的 $c=1,d=0,\pm1$：
- $(1,0)$ 恰在 $|z|=1$ 时满足；
- $(1,1)$ 要求 $|z|^2+1+2x=1$，即 $|z|=1$ 且 $x=-1/2$，仅在 $\rho$ 成立；
- $(1,-1)$ 同理仅在 $\rho+1$ 成立。

所以非弧点（即使在垂直边上）只有 $(0,1)$；非角点的弧上另有 $(1,0)$；在两个角按上面的对应各再多一个底行。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**解 17.3。** 取
$$
S=\begin{pmatrix}0&-1\\1&0\end{pmatrix},\quad
T=\begin{pmatrix}1&1\\0&1\end{pmatrix}.
$$
则
$$
ST=\begin{pmatrix}0&-1\\1&1\end{pmatrix},\qquad
(ST)^2=\begin{pmatrix}-1&-1\\1&0\end{pmatrix},\qquad
(ST)^3=\begin{pmatrix}-1&0\\0&-1\end{pmatrix}.
$$
固定条件 $-1/(z+1)=z$ 等价于 $z^2+z+1=0$，位于上半平面的根恰是 $\rho$。在 $\mathrm{SL}_2(\mathbb Z)$ 中三次方为 $-I$、六次方为 $I$，且一次和二次都不是 $I$，所以阶为六；在 $\Gamma$ 中 $-I$ 与 $I$ 是同一元，前两个幂也都不是 $\pm I$，故阶恰为三。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**解 17.4。** 写 $z=-1/2+2i$。若 $\gamma z$ 仍在基本域，基本域中的高度最大性作用于 $\gamma$ 与逆元，得到 $|cz+d|=1$。若 $c\ne0$，则 $|cz+d|\ge2|c|\ge2$，不可能，故 $\gamma$ 只能为整数平移。使 $-1/2+a\in[-1/2,1/2]$ 的整数 $a$ 只有零和一，两个像都在域内。若一个整数平移固定某点，平移量必为零；同样的高度论证适用于另一个代表。故二者稳定子都平凡。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**解 17.5。** 代入 $Sz=-1/z$，
$$
w(Sz)=\frac{1+iz}{1-iz}
=\frac{i(z-i)}{-i(z+i)}=-w(z).
$$
若局部全纯标量函数展开成 $\sum_{r\ge0} a_r w^r$，不变性等价于 $a_r=(-1)^r a_r$，所以奇数次项全部消失。反过来，任一收敛级数 $\sum_{j\ge0}a_{2j}(w^2)^j$ 都不变。第 17.2 节排除了不固定 $i$ 的局部识别，因而 $w^2$ 正是这里描述商邻域所需的坐标。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**解 18.1。** 矩阵 $S$ 的底行为 $(1,0)$，在固定点 $i$ 对权六形式的乘因子为 $i^6=-1$，所以 $E_6(i)=0$。矩阵 $ST$ 的底行为 $(1,1)$，在固定点 $\rho$ 对权四形式的乘因子为 $(\rho+1)^4=e^{4\pi i/3}\ne1$，所以 $E_4(\rho)=0$。前者贡献至少 $1/2=6/12$，后者至少 $1/3=4/12$。所有项非负，且右边恰为这些值，因此各自的零点重数就是一，尖点与其余轨道都无零点。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**解 18.2。** 非零尖点形式的 $v_\infty$ 至少为一，而 $8/12,10/12<1$。按 (18.1) 不可能，故 $S_8=S_{10}=0$。权八的 $E_4^2$ 和权十的 $E_4E_6$ 分别有尖点常数一。对任意相应权的 $f$，减去它的尖点常数乘以该形式，差便是零尖点形式，因而 $f$ 是所选形式的倍数。由常数非零，这两种形式分别张成一维空间。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**解 18.3。** 已知 $D$ 的尖点次数为一。给 $f\in S_{12}$，取其 $q$ 项系数与 $D$ 的 $q$ 项系数之比 $\lambda$。则 $f-\lambda D$ 若非零，其尖点次数至少二，与 (18.1) 的上界一矛盾。因此 $S_{12}=\mathbb CD$。若 $aE_4^3+bE_6^2=0$，在 $i$ 取值，利用 $E_4(i)\ne0$ 与 $E_6(i)=0$ 得 $a=0$；看尖点常数又得 $b=0$。给任意 $M_{12}$ 中的形式，减去尖点常数乘 $E_4^3$，就剩 $D=E_4^3-E_6^2$ 的倍数。故所列两项确实是基。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**解 18.4。** 非零尖点形式由 (18.1) 的上界 $24/12=2$ 可知尖点次数只能为一或二。乘法保留尖点首项非零，故 $DE_4^3$ 和 $D^2$ 在尖点分别恰为一重、二重，两种情况都出现。若 $f$ 的尖点次数至少二，减去适当倍数的 $D^2$ 消掉 $q^2$ 项，差若非零就至少三重，不可能。所以至少二重的子空间是 $\mathbb CD^2$，包含零函数。任意 $f\in S_{24}$ 先减去 $DE_4^3$ 的倍数消掉 $q$ 项，就落在这个子空间。两项以不同的首个非零幂次独立，故 $\{DE_4^3,D^2\}$ 为一组基。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**解 18.5。** 权约束化为 $2a+3b=13$，故 $b$ 为奇数、且 $b\le4$。两种可能为 $(a,b)=(5,1),(2,3)$。因此 $M_{26}$ 二维，基为 $E_4^5E_6$ 和 $E_4^2E_6^3$。在 $i$ 处，$E_4$ 非零而 $E_6$ 恰为一重零，故两项重数分别为一和三；第一项是恰为一重的单项式。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**解 19.1。** 若 $j(A,z)=c_Az+d_A$，直接乘矩阵底行得到 $j(AB,z)=j(A,Bz)j(B,z)$。同时 $\det(AB)=\det A\det B$，代入定义即有 $(f\|_k A)\|_k B=f\|_k(AB)$。将 $A$ 换成 $tA$（$t>0$）时，分式线性变换不变，分母的 $j$ 乘 $t$，分子的行列式幂乘 $t^k$，二者抵消。特别对 $A=tI$，有 $f\|_k(tI)=f$；第十三章的 $|_k$ 不含行列式幂，所以 $f|_k(tI)=t^{-k}f$。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**解 19.2。** 在 $y\ge Y\ge1$，基本域横向宽度为一。两函数之积的模不超过 $C^2e^{-4\pi y}$，乘上 $y^4d\mu$ 后需积 $y^2e^{-4\pi y}$。令 $h=4\pi$，两次分部积分给
$$
C^2\int_Y^\infty e^{-hy}y^2\,dy
=C^2e^{-hY}\left(\frac{Y^2}{h}+\frac{2Y}{h^2}+\frac{2}{h^3}\right).
$$
这就是高处部分的绝对值上界，不需要被积函数本身为实或非负。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**解 19.3。** 写 $\gamma=\begin{pmatrix}a&b\\c&d\end{pmatrix}$。$H_A$ 要求 $A\gamma A^{-1}=\begin{pmatrix}a&pb\\c/p&d\end{pmatrix}$ 仍为整数矩阵，故条件是 $c\equiv0\pmod p$；$H'_A$ 要求 $A^{-1}\gamma A=\begin{pmatrix}a&b/p\\pc&d\end{pmatrix}$ 为整数，故条件是 $b\equiv0\pmod p$。第一个条件等价于 $\Gamma$ 在剩余域射影直线上稳定 $[1:0]$。矩阵 $\begin{pmatrix}1&0\\m&1\end{pmatrix}$ 可将它送到任意 $[1:m]$，而 $S$ 把它送到 $[0:1]$，所以该轨道覆盖全部 $p+1$ 个点。由轨道与稳定子的陪集对应，指数为 $p+1$。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**解 19.4。** $\det A=6$，故
$$
A^\ast=6A^{-1}=\begin{pmatrix}3&-1\\0&2\end{pmatrix}.
$$
左乘 $\begin{pmatrix}1&1\\0&1\end{pmatrix}\in\Gamma$，得到 $\begin{pmatrix}3&1\\0&2\end{pmatrix}$，其右上元在 $0$ 与 $2$ 之间（含零、不含二），正是第十三章所用代表。这一左乘不改模形式的 $\|_k$ 值，因为 $f$ 对 $\Gamma$ 不变。而 $A^\ast$ 与 $A^{-1}$ 只差正标量六，$\|_k$ 对这类伸缩不变。故用整数代表计算所得函数，正是 $f\|_k A^{-1}$。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**解 19.5。** 自伴性与正定性先给 $\lambda,\mu$ 为实数。再比较 $\langle T_nf,g\rangle=\langle f,T_ng\rangle$ 得 $(\lambda-\mu)\langle f,g\rangle=0$，所以相互正交。将范数平方展开，两个交叉项因而消失，所得就是题中的公式。特征形式的归一化是首个 $q$ 系数等于一。若把 $f$ 除以其范数，新的范数是一，但首个系数变成 $1/\|f\|$；这两个归一化一般不相同。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**解 20.1。** 写 $v=-u^2/6+u^4/120+O(u^6)$。由 $(1+v)^{-2}=1-2v+3v^2+O(v^3)$，
$$
\frac1{\sin^2u}=\frac1{u^2}\left(1+\frac{u^2}{3}
+\left(-\frac1{60}+\frac1{12}\right)u^4+O(u^6)\right).
$$
故所求 $u^2$ 项系数为 $1/15$。把 $u=\pi z$ 代入后再乘 $\pi^2$，$z^2$ 项系数是 $\pi^4/15$。另一方面，周期和里 $m=0$ 项只贡献 $z^{-2}$，而 $m\ne0$ 的展开 $m^{-2}(1+z/m)^{-2}$ 的二次系数是 $3m^{-4}$，合为 $6\zeta(4)$。比较得到 $\zeta(4)=\pi^4/90$。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**解 20.2。** $E_4=1+240q+2160q^2+O(q^3)$，所以 $E_4^3$ 的前两正次系数是 $720$ 与 $3\cdot2160+3\cdot240^2=179280$。将它乘 $\Delta=q-24q^2+252q^3+O(q^4)$，$U$ 的 $q^2,q^3$ 系数依次为 $720-24=696$、$179280-24\cdot720+252=162252$。而 $V=\Delta^2$ 的 $q^4$ 项只来自两份 $q^2$，或 $q$ 与 $q^3$ 的两种顺序，故是 $(-24)^2+2\cdot252=1080$。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**解 20.3。** 矩阵的迹为 $696+384=1080$，行列式为 $696\cdot384-20736000=-20468736$。所以特征多项式为
$$
X^2-1080X-20468736=(X-540)^2-144\cdot144169 .
$$
其两根是 $\lambda_\pm$。设归一化形式为 $U+bV$，则特征方程的第一行要求 $696+b=\lambda$，即 $b=\lambda-696$。第二行等价于 $20736000+384(\lambda-696)=\lambda(\lambda-696)$，恰与特征多项式为零等价。所以这确是特征向量，且 $q$ 系数为一；其 $q^2$ 系数为 $696+b=\lambda$。两个特征值各有一条直线，相互不重复。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**解 20.4。** 由于 $\Delta$ 在上半平面无零、在尖点恰一级消失，除以 $\Delta$ 将 $S_{20}$ 同构到 $M_8$。后者由 $E_4^2$ 张成，所以 $\Delta E_4^2$ 张成 $S_{20}$，其 $q$ 系数是 $1$。$E_4^2$ 的 $q$ 系数是 $480$，故 $\Delta E_4^2$ 的 $q^2$ 系数是 $480-24=456$，正是 $T_2$ 的特征值。这里对任何 $T_n$，只要它保持一维尖点空间，就必以标量作用；自伴性不负责这个一维情形的共同特征性质。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**解 20.5。** 因权为二十四、素数二的特征值为 $\lambda_\pm$，用第十四章的局部因子，写 $X=2^{-s}$：
$$
(1-\lambda_\pm X+2^{23}X^2)^{-1}.
$$
由同章的递推，$a_4(f_\pm)=\lambda_\pm^2-2^{23}$。域自同构 $\sqrt{144169}\mapsto-\sqrt{144169}$ 不改有整数系数的 $U,V$，只把 $f_+$ 的系数因子 $\lambda_+-696$ 换成 $\lambda_--696$。所以它把 (20.2) 作为整个 Fourier 级数逐项换到另外一条，不只是交换一个特征值；两个 Euler 因子的所有级数系数也同样交换。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**解 21.1。** $\begin{pmatrix}2&1\\5&3\end{pmatrix}$ 的行列式为 $6-5=1$，左下元是五，所以属于 $\Gamma_0(5)$，且把 $\infty$ 送到 $2/5$。$\begin{pmatrix}-2&3\\-5&7\end{pmatrix}$ 的行列式为 $-14+15=1$，也属于 $\Gamma_0(5)$，把 $0$ 送到 $3/7$。第一个分母可被五整除，(21.1) 给宽度一；第二个分母不可被五整除，宽度为五。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**解 21.2。** 第一矩阵的底行模三是 $(2,0)$，代表 $[1:0]$，所以属于 $\Gamma_0(3)S$。右乘 $S^{-1}$ 得 $\begin{pmatrix}-1&2\\-3&5\end{pmatrix}$，其左下元确可被三整除。第二矩阵底行是 $(1,2)$，所以属于 $\Gamma_0(3)ST^2$。右乘 $(ST^2)^{-1}=\begin{pmatrix}2&1\\-1&0\end{pmatrix}$ 得 $\begin{pmatrix}1&1\\0&1\end{pmatrix}$，同样在小群中。这两次计算都是把所给矩阵写成某个小群元素左乘指定代表。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**解 21.3。** 写 $\sigma=\begin{pmatrix}a&b\\c&d\end{pmatrix}$。$T^h=I+hE_{12}$；在 $\sigma E_{12}\sigma^{-1}$ 中，只用到 $\sigma$ 的第一列 $(a,c)^{\mathsf T}$ 和 $\sigma^{-1}$ 的第二行 $(-c,a)$。因此共轭的左下元为 $-hc^2$，与 $\sigma$ 的第二列无关。对于 $5/14$，$c=14$ 已被七整除，最小 $h$ 为一；对于 $4/9$，$c=9$ 在模七下非零，必须且只需 $h$ 是七的倍数，最小为七。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**解 21.4。** 由右作用公式 $(f|_k\sigma T^a)(z)=(f|_k\sigma)(z+a)$。原坐标 $q_r$ 因而乘以 $\xi=\exp(2\pi i a/h_r)$，新展开为 $\sum_{n\ge m}b_n\xi^n q_r^n$。每个乘因子都非零，最先出现的次数仍是 $m$；常数项的因子为一，所以常数是否消失也完全不变。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**解 21.5。** $I$ 所在陪集因 $T\in\Gamma_0(p)$ 而固定。其余 $p$ 个由 $ST^j\mapsto ST^{j+1}$ 循环，因 $ST^pS^{-1}\in\Gamma_0(p)$，绕 $p$ 步回到 $S$，少于 $p$ 的步数未回到原陪集。对任一代表 $\sigma$，$\Gamma_0(p)\sigma T^h=\Gamma_0(p)\sigma$ 等价于 $\sigma T^h\sigma^{-1}\in\Gamma_0(p)$，故最小回返时间就是 $\sigma\infty$ 的尖点宽度。$I$ 的尖点为 $\infty$、宽一；$S$ 的尖点为零、宽 $p$。两条轨道的长度之和即总指数 $p+1$。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**解 22.1。** $\Delta(z)=q-24q^2+O(q^3)$。在 $\infty$，$V_3\Delta(z)=q^3-24q^6+O(q^9)$，故零点三重。在 $0$ 处用原始 $|_{12}S$，由 (22.1) 得
$$
((V_3\Delta)|_{12}S)(z)
=3^{-12}(q_0-24q_0^2+O(q_0^3)),
$$
故在对应尖点坐标中是恰好一重。不能把 $q_0$ 的首项混进周期一的展开中。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**解 22.2。** 模五下 $a=2,d=3,u=1$，得到 $j\equiv3(1+3b)\equiv 3+4b$。当 $b=0,1,2,3,4$ 时，$j$ 依次是 $3,2,1,0,4$。取 $b=1$，$j=2$，直接算得
$$
\begin{pmatrix}1&1\\0&5\end{pmatrix}
\begin{pmatrix}2&1\\5&3\end{pmatrix}
\begin{pmatrix}1&-2/5\\0&1/5\end{pmatrix}
=\begin{pmatrix}7&-2\\25&-7\end{pmatrix}.
$$
它的行列式为 $-49+50=1$，且左下元可被五整除，确实在 $\Gamma_0(5)$ 中。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**解 22.3。** 在 $(\Delta,V_2\Delta)$ 基中，(22.3) 给出 $\begin{pmatrix}-24&1\\-2048&0\end{pmatrix}$。特征多项式是 $X^2+24X+2048$，判别式 $-7616=-64\cdot119$，两根
$$
\alpha_\pm=-12\pm 4i\sqrt{119}.
$$
归一化特征形式为 $\Delta-\alpha_\mp V_2\Delta$，因为两根的和为 $-24$、积为 $2048$，代入 (22.3) 即得相应特征方程，而第二项不影响 $q$ 的系数。对任何正定 Hermite 内积，自伴算子的特征值必须实：在非零特征向量上两边配对得到 $(\alpha-\bar\alpha)\|v\|^2=0$。因此这个算子不可能在所述二维空间上对这种内积自伴。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**解 22.4。** 含行列式因子的 Fricke 作用在给定基下为
$$
\begin{pmatrix}0&p^{-k/2}\\p^{k/2}&0\end{pmatrix}.
$$
将它作用在列 $(1,-p^{k/2})^{\mathsf T}$，得到 $(-1,p^{k/2})^{\mathsf T}$，所以 $g=f-p^{k/2}V_pf$ 的特征值为 $-1$。第一项的 $q$ 系数为一，第二项从 $q^p$ 起，故仍归一化。搬到 $0$ 的坐标后，$f|_k S=f(z)$ 从 $q_0^p$ 起，而 $-p^{k/2}(V_pf)|_k S=-p^{-k/2} f(z/p)$ 从 $-p^{-k/2}q_0$ 起。因为 $p>1$，这两项不会在首项抵消，故首项是 $-p^{-k/2}q_0$。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**解 22.5。** 若重复根为 $\alpha$，则 $a_p=2\alpha$、$p^{k-1}=\alpha^2$。减去标量部分后矩阵变为
$$
[U_p]-\alpha I=\begin{pmatrix}\alpha&1\\-\alpha^2&-\alpha\end{pmatrix}.
$$
它非零，因为右上元为一；其行列式为零，所以秩恰为一。核是一维，由 $(1,-\alpha)^{\mathsf T}$ 张成，对应唯一特征线 $\mathbb C(f-\alpha V_pf)$。矩阵平方为零，而矩阵不为零，故 $U_p$ 的最小多项式为 $(X-\alpha)^2$，不能对角化。这个结论只用“双根”的假设，并没有断言对真实的一级特征形式一定存在这样的素数。

</div>

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**练习 23.1 解答。** 矩阵列的最小坐标赋值为二。除去公共因子 $\varpi^2$ 后，得到
$$
M=\mathcal O(e_1+\varpi e_2)+\varpi^3\mathcal Oe_2.
$$
$e_1+\varpi e_2,e_2$ 是 $L_0$ 的一组整基，故相对指数为三，到根距离也是三。唯一内邻居由 $\mathcal O(e_1+\varpi e_2)+\varpi^2\mathcal Oe_2$ 代表。原矩阵行列式为 $\varpi^{2+5}=\varpi^7$，代入公式 $7-2\cdot2=3$，与标准形一致。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**练习 23.2 解答。** 在 $M/\varpi M$ 中用 $e_1,\varpi^2e_2$ 的像为基。三条线分别是两个坐标方向与它们的和，逆像依次为
$$
\mathcal O e_1+\varpi^3\mathcal O e_2,\qquad
\varpi\mathcal O e_1+\varpi^2\mathcal Oe_2,\qquad
\mathcal O(e_1+\varpi^2 e_2)+\varpi^3\mathcal Oe_2 .
$$
第一、三项在 $L_0$ 中已经归一，且第二指数为三。在第二项乘 $\varpi^{-1}$ 得 $\mathcal Oe_1+\varpi\mathcal Oe_2$，指数为一。因此三个距离依次为 $3,1,3$，仅第二个邻居向根靠近。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**练习 23.3 解答。** 在根发出的唯一路径上，第 $j$ 层祖先分别为 $[L_x^{(j)}]$ 和 $[L_y^{(j)}]$，直到达到各自的 $r,s$；这是反复使用 (23.3)，并将第零层取为根。对于 $j\ge1$，这些代表均已归一。它们相等当且仅当 $x-y\in\varpi^j\mathcal O$：若成立，两生成向量相差在第二项内；反之把 $e_1+xe_2$ 写到另一方的生成元下，比较 $e_1$ 的系数得主生成元的系数为一，因此第二坐标之差必被 $\varpi^j$ 整除。故它们共同的最深层是 $j_*=\min\{r,s,\nu(x-y)\}$。树上的唯一路径先退到该点，再走向另一顶点，距离为
$$
r+s-2j_*.
$$
例中 $\nu(x-y)=2$，所以距离是 $3+5-4=4$。若 $x=y$，公式则化为 $|r-s|$。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**练习 23.4 解答。** 最小元素赋值为 $-2$，而 $\det A=\varpi^{-2}(\varpi+\varpi^3)-\varpi^{-1}=\varpi$，故距离 $1-2(-2)=5$。定义 $\epsilon(g)=\nu(\det A)\bmod2$；乘标量 $a$ 使行列式的赋值加 $2\nu(a)$，故它是 $G$ 上的良定义量，且行列式的乘法使它成为到 $\mathbb Z/2\mathbb Z$ 的群同态。本章的距离公式表明 $go$ 的距离奇偶性就是 $\epsilon(g)$。任意顶点写为 $ho$，经 $g$ 后颜色由 $\epsilon(h)$ 变为 $\epsilon(gh)=\epsilon(g)+\epsilon(h)$。因此当 $\epsilon(g)=1$ 时交换两类，否则分别保持。给定的 $A$ 属于交换两类的情形。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**练习 23.5 解答。** 设射线上的第 $d$ 个顶点的归一格为 $M_d$。由 (23.2)，$M_d$ 包含 $\varpi^d L_0$，而 $M_d/\varpi^d L_0$ 是 $(\mathcal O/\varpi^d\mathcal O)^2$ 中由一个原始向量生成的自由秩一直接因子。由 (23.3) 可知
$$
M_{d+1}+\varpi^d L_0=M_d.
$$
所以这些秩一直线逐层还原相容。选第一级中非零的一个坐标，此坐标在各级仍是单位。将每级的生成向量唯一归一为该坐标等于一，另一坐标便给出一组相容的剩余类。用完备性 $\mathcal O\simeq\varprojlim_d \mathcal O/\varpi^d\mathcal O$，得到唯一的向量 $u\in L_0$，所选坐标为一。其 $F$-直线不依赖归一坐标的选择，因为两种所得向量的二维行列式在每一级都为零，而 $\bigcap_d\varpi^d\mathcal O=0$。

反过来，给定 $F$-直线，选其中在 $L_0$ 原始的向量 $u$。所有原始生成向量只差单位，故 $M_d=\mathcal O u+\varpi^d L_0$ 不依赖选择。扩充 $u$ 成 $L_0$ 的基后立见 $M_d$ 的指数为 $d$；其内邻居是 $M_{d-1}$。于是得到唯一从根出发的测地射线，且与刚构造的方向互逆。

</div>

## 第二十四章

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**练习 24.1 解答。** 连用 (24.2)，
$$
A_1^3=A_3+(2q+1)A_1,\qquad
A_1^4=A_4+(3q+1)A_2+(2q+1)(q+1)I .
$$
回根的四步游走分两类。第二步已回根时，头两步是任选一个邻居立刻返回，后两步同样自由选择，因此有 $(q+1)^2$ 条。第二步达距离二时，前两步有 $(q+1)q$ 种选法，最后两步必须沿唯一路径回根，不再有选择。合计 $(q+1)^2+(q+1)q=(q+1)(2q+1)$，核对了常数项。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**练习 24.2 解答。** 归一特征值为零使根处条件给 $\Phi(1)=0$，其余递推化为 $\Phi(n+1)=-\Phi(n-1)/3$。从 $\Phi(0)=1$ 得
$$
\Phi(1)=0,\quad \Phi(2)=-1/3,\quad
\Phi(3)=0,\quad \Phi(4)=1/9.
$$
对未归一化的 $A_d$，在根处是对半径 $d$ 的全部 $s_d$ 个点求和，而 $\Phi(0)=1$，故该特征值为 $s_d\Phi(d)$，不是单个顶点值。$s_2=4\cdot3$，$s_4=4\cdot27$，所以两个所求的特征值是 $-4$ 与 $12$。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**练习 24.3 解答。** 任一顶点的 $d$ 球面有 $s_d$ 个点（由群的传递性或直接以它作根计数），故 $A_d1=s_d\cdot1$。特别 $B_1$ 的特征值为 $(q+1)/\sqrt q=\sqrt q+1/\sqrt q$，其无序参数为 $\{\sqrt q,1/\sqrt q\}$。树的球面在任意距离都非空，因此顶点无穷；常值函数的模方在每点是一，求和发散。所以它虽是顶点函数上的特征函数，不能据此断言相同数值是平方可和空间上的特征值。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**练习 24.4 解答。** 写 $\lambda=2\eta$，其中 $\eta=1$ 或 $-1$。由 (24.3) 的分母为 $(1-\eta u)^2$，其倒数的第 $d$ 次系数是 $(d+1)\eta^d$。乘上分子即可得
$$
b_0=1,\qquad b_d=\eta^d\bigl(d+1-q^{-1}(d-1)\bigr)\quad(d\ge1).
$$
对于 $d=1$，分子里的二次项无贡献，公式仍给 $2\eta$。因此 $\Phi(0)=1$，而在 $d\ge1$ 时
$$
\Phi(d)=\eta^d q^{-d/2}\frac{q}{q+1}\bigl(d+1-q^{-1}(d-1)\bigr).
$$
这是从重根展开直接得到的，不需要除以两根之差。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**练习 24.5 解答。** $A_2=A_1^2-(q+1)I$。平方后以练习 24.1 的 $A_1^4$ 展开并合并得
$$
A_2^2=A_4+(q-1)A_2+q(q+1)I .
$$
独立计数时，取起点 $v$、终点 $w$，中间点 $z$ 须同时距两端为二。设 $z$ 与两端测地线相接于 $v$ 起算第 $i$ 个顶点，且 $z$ 离它 $j$ 条边；若两端距 $n$，则 $i+j=n-i+j=2$，所以只能有 $n=0,2,4$。$n=0$ 时共有 $s_2=q(q+1)$ 个。$n=4$ 时中点本身是唯一可能。$n=2$ 时需从中点离开原测地线一条边；中点的 $q+1$ 条边中已有两条用于通向两端，只有 $q-1$ 条可用。于是三项系数均与代数计算一致。

</div>

## 第二十五章

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**练习 25.1 解答。** 第二行的最小赋值是 $-2$；归一得到 $(1,\varpi)$。取
$$
k_0=\begin{pmatrix}\varpi&1\\-1&0\end{pmatrix},\qquad
Ck_0=\begin{pmatrix}\varpi&1\\0&\varpi^{-2}\end{pmatrix}.
$$
前一矩阵行列式为一，后一矩阵对角比值是 $\varpi^3$，故其赋值是三。也可读 $\nu(\det C)-2r(C)=-1-2(-2)=3$。所以球形值是 $f_z^0([C])=q^{-3/2}z^3$。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**练习 25.2 解答。** $\ell(y)$ 的行列式为一，第二行的最小赋值是 $\min\{\nu(y),0\}$。当 $y\in\mathcal O$（含零）时指数 $m(C)=0$，故值为一；这也与矩阵在 $K$ 中一致。当 $\nu(y)=-j<0$ 时，$m(C)=2j$，故
$$
f_z^0(\ell(y))=q^{-j}z^{2j}.
$$
注意第二行的最小赋值要乘上 $-2$ 才给对角比值的指数，不能直接用 $\nu(y)$ 取代它。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**练习 25.3 解答。** $z=\sqrt q$ 时 $q^{-n/2}z^n=1$ 对所有整数 $n$ 成立，故 $f_z^0$ 常为一。反之由单位元的归一值知常值只能是一；在 $\operatorname{diag}(\varpi,1)$ 处的值为 $q^{-1/2}z$，故 $z=\sqrt q$。在该对角点，$f_z^0$ 与 $f_{z^{-1}}^0$ 的值分别为 $q^{-1/2}z$ 与 $q^{-1/2}z^{-1}$，除非 $z^2=1$，二者不相等；若 $z^2=1$，两个参数相同，函数也相同。球形 Hecke 特征记录的是算子在各自的一维直线之上的标量，只依赖 $z+z^{-1}$，而不是直接记录诱导函数在每个矩阵处的值。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**练习 25.4 解答。** 先由 $\lambda=2+1/2=5/2$ 得 $A_1$ 的未归一化标量是 $5\sqrt3/2$。由 $A_2=A_1^2-(q+1)I$，其标量为 $75/4-4=59/4$。在根处 $A_2$ 的求和共有 $s_2=(q+1)q=12$ 项，径向函数每项相同，且在根处是单位值。因此距离二每个点的值为 $(59/4)/12=59/48$。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**练习 25.5 解答。** 倍乘标量 $c$ 时，对角元的两个赋值都加 $\nu(c)$，角色之积因此乘 $(z_1z_2)^{\nu(c)}$。所有整数都可实现为 $\nu(c)$，故良定义恰在 $z_1z_2=1$ 时成立；此时角色可写成 $z_1^{\nu(a/d)}$。再乘半次模长 $|a/d|^{1/2}$ 不改变条件，因为对角比值本身不受标量倍乘影响。

</div>

## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**练习 26.1 解答。** 乘得
$$
w n(x)t_2=\begin{pmatrix}0&-1\\\varpi^2&x\end{pmatrix}.
$$
行列式赋值二、第二行的最小赋值 $\min\{2,\nu(x)\}$，故球形值由两者给出。对 $\nu(x)\ge2$ 的整球，这个值为 $q z^{-2}$，体积为 $q^{-2}$，得到 $q^{-1}z^{-2}$。当 $\nu(x)=1$，值为一、测度为 $q^{-1}(1-q^{-1})$；当 $\nu(x)=0$，值为 $q^{-1}z^2$、测度为 $1-q^{-1}$。三部分上角色均为一。外一层 $\nu(x)=-1$ 上球形值为 $q^{-2}z^4$，角色积分为 $-1$；更远层的角色积分都为零。合计
$$
W_z(t_2)=q^{-1}\bigl(z^{-2}+(1-q^{-1})(1+z^2)-q^{-1}z^4\bigr)
=(1-q^{-1}z^2)q^{-1}(z^2+1+z^{-2}).
$$
除以 $W_z(1)=1-q^{-1}z^2$ 后，正是 (26.1)。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**练习 26.2 解答。** 由有限和 $S_1(2)=2+\tfrac12=\tfrac52$、$S_2(2)=4+1+\tfrac14=\tfrac{21}4$，得
$$
\widetilde W_z(t_1)=\frac{5}{2\sqrt2},\qquad
\widetilde W_z(t_2)=\frac{21}{8}.
$$
特征二的剩余加法群上，非平凡角色在 $1$ 处为 $-1$，故 $\psi(\varpi^{-1})=-1$，第三个值是 $-5/(2\sqrt2)$。这里是延续函数的值。球形向量在远处赋值层的绝对积分量含 $|z|^{2r}$；$|z|=2$ 时该因子不衰减，因此不能用第26.1节的绝对收敛论证，事实上在这些对角点上绝对积分发散。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**练习 26.3 解答。** 因 $t_j n(y)=n(\varpi^j y)t_j$，左侧变换乘的正是 $\psi_j(y)$。右 $K$ 不变仍成立，而且 Hecke 算子从右边求和，与左乘 $t_j$ 的预合成交换。因此其 Hecke 特征与原函数相同。在对角上 $W'_j(t_m)=\widetilde W_z(t_{j+m})$，故 $m<-j$ 全为零，而 $m=-j$ 的值恰为一。例取 $j=1,z=i$，则 $W'_1(1)=q^{-1/2}(i+i^{-1})=0$，但在 $t_{-1}$ 处为一，所以函数并未消失。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**练习 26.4 解答。** 写 $\sigma=\operatorname{Re}s$。级数的绝对项为 $2^{-m\sigma}S_m(3)$，因为 $S_m(3)$ 为正实数。由
$$
3^m\le S_m(3)\le(m+1)3^m
$$
可知 $\sigma>\log_2 3$ 时绝对收敛；若 $\sigma\le\log_2 3$，项的模至少为 $(3\cdot2^{-\sigma})^m$，在边界甚至不小于一，故不收敛。收敛域上的值为
$$
Z(s)=\frac{1}{(1-3\cdot 2^{-s})(1-\tfrac13\,2^{-s})}.
$$

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**练习 26.5 解答。** 写 $\eta=\pm1$。和里的每一项都是 $\eta^m$，故在 $m\ge0$ 时 $\widetilde W_\eta(t_m)=(m+1)\eta^m q^{-m/2}$，负次为零。$Z(s)=(1-\eta q^{-s})^{-2}$，因为和式系数为 $(m+1)\eta^m$。在 $m=1$ 时，归一 Whittaker 值为 $2\eta/\sqrt q$。同一参数的径向球形函数在根邻居处为 $2\eta\sqrt q/(q+1)$。原因是球形函数在根处有 $q+1$ 个等值邻居，而 Whittaker 递推在单位元处有 $q$ 个相同的正向值和一个因 $\psi$ 左变换而为零的负向值，两者的起始方程不同。

</div>

## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**练习 27.1 解答。** 对行 $(x,1)$ 右乘三矩阵，分别得到 $(x+u,1)$、$(ax,1)$、$(1,x)$，所以给出 $x\mapsto x+u$、$x\mapsto ax$ 与 $x\mapsto1/x$。前两者保持 $\infty$；后一者交换 $0$ 与 $\infty$。因此前两种在紧支代表上只是代入，无常数可减；最后一种需用 $f(1/x)-f(0)$，并在 $x=0$ 把 $1/x$ 当成 $\infty$。减项保证新的代表在 $\infty$ 处为零。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**练习 27.2 解答。** $\operatorname{vol}(\varpi\mathcal O)=q^{-1}$，故 $f$ 的积分是 $1-q^{-1}$。其两个支撑球都在 $H$ 内，而 $\operatorname{vol}(H)=q^2$。若 $x\in H$，平移平均按同一个 $H$ 积分，值为 $q^{-2}(1-q^{-1})$；若 $x\notin H$，所扫陪集与 $\mathcal O$ 不交，值为零。再把平均对 $F$ 积分，乘回 $q^2$，得原积分 $1-q^{-1}$。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**练习 27.3 解答。** 原积分是 $q^{-1}-q^{-1}=0$，且 $f(0)=1$。反演后在 $x\notin\mathcal O$ 时 $1/x\in\varpi\mathcal O$，减去 $1$ 得零；在 $x\in\varpi\mathcal O$ 时 $f(1/x)=0$（包含 $x=0$ 的无限点约定），减去 $1$ 得负一。对于单位，$x^{-1}$ 归约为 $1$ 当且仅当 $x$ 归约为 $1$，所以在 $1+\varpi\mathcal O$ 上得负二，其余单位上为负一。因此代表是 $-\mathbf 1_{\mathcal O}-\mathbf 1_{1+\varpi\mathcal O}$，积分为 $-1-q^{-1}$。反演不是加法平移，式 (27.3) 还要减去在新的无穷远点的值，故加法 Haar 测度的平移不变性并不要求这个积分保持。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**练习 27.4 解答。** 令 $K$ 的 Haar 体积为一。$\varpi\mathcal O$ 是射影方向归约为 $[0:1]$ 的完整纤维，$1+\varpi\mathcal O$ 是归约为 $[1:1]$ 的完整纤维。剩余的 $q+1$ 个方向在归约群的作用下传递，每个方向对应的群元素子集为同一个稳定子的陪集，测度相等。因此这两个指示函数分别平均为常值 $1/(q+1)$。它们的商类都非零，但平均后均落入常值子空间而化为零。一般固定商类若存在，对提升作同样的 $K$ 平均仍代表该类，却必是常值，所以商没有非零 $K$ 固定向量。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**练习 27.5 解答。** 将矩阵代表乘标量只给行列式赋值加一个偶整数，故 $\epsilon$ 定义良好。行列式赋值对乘法可加，且在整可逆矩阵上为零，所以它是所述一维表示。上三角 $b$ 的两项指数 $\nu(ad)$ 与 $\nu(a/d)$ 同奇偶，故 $\theta_{-\sqrt q}(b)=\epsilon(b)\theta_{\sqrt q}(b)$。于是 $f\mapsto\epsilon f$ 把 $V_{\sqrt q}$ 的函数变为 $V_{-\sqrt q}$ 的函数；右平移 $\epsilon(g)$ 又多乘 $\epsilon$ 在平移元素上的值。因此这个变换给
$$
0\longrightarrow\epsilon
\longrightarrow V_{-\sqrt q}
\longrightarrow\mathrm{St}\otimes\epsilon\longrightarrow0.
$$
扭两次复原，若新列分裂，原列也分裂，故新列不分裂。因为 $\epsilon|_K=1$，原常值的 $K$ 固定线变成 $\mathbb C\epsilon$，仍在一维子表示中，商的 $K$ 固定空间仍为零。

</div>

## 第二十八章

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

**练习 28.1 解答。** 两个矩阵的行列式赋值都是 $-1$。第一个矩阵第二行最小赋值为 $-2$，故 $m=-1-2(-2)=3$，归一第二行为 $(1,\varpi)$，用第二轨道的 $B_f$，所得值 $3\alpha^3$。第二个矩阵第二行最小赋值为 $-1$，故 $m=1$，归一第二行为 $(\varpi,1)$，用第一轨道的 $A_f$，所得值 $2\alpha$。最小赋值决定引入的角色倍数；归约后的方向才决定取哪个初值。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

**练习 28.2 解答。** 从 (28.2) 求得特征值 $q$ 的线由 $(1,1)$ 张成，特征值 $-1$ 的线由 $(-q,1)$ 张成。投影为 $(1+H)/(q+1)$，即
$$
(A_f,B_f)\longmapsto
 \frac{A_f+qB_f}{q+1}(1,1).
$$
当 $q=3$，该投影把 $(5,2)$ 送到 $(11/4,11/4)$，剩余向量为 $(9/4,-3/4)=-(3/4)(-3,1)$，正落在第二条线。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

**练习 28.3 解答。** $\alpha=1/\sqrt3$，记 $\lambda=\sqrt3$。$U=\lambda I_2+N$，其中 $N_{21}=2/\sqrt3$ 且其余项为零，$N^2=0$。特征线由 $(0,1)$ 张成；例如 $v=(\sqrt3/2,0)$ 满足 $(U-\lambda)v=(0,1)$，是广义特征向量。二项式展开在一次 $N$ 后截断，得到
$$
U^m=
\begin{pmatrix}
\lambda^m&0\\
m\lambda^{m-1}(2/\sqrt3)&\lambda^m
\end{pmatrix}.
$$
可见重特征值不使这个求和的迭代退化成单纯的标量幂。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

**练习 28.4 解答。** $rs=\operatorname{diag}(1,-\varpi)$，乘标量 $\varpi^{-1}$ 后与 $t^{-1}=\operatorname{diag}(\varpi^{-1},1)$ 仅差对角单位 $\operatorname{diag}(1,-1)\in I$。左乘 $r$ 把 $IsI/I$ 的代表一一送到 $IrsI/I$，因为 $r$ 正规化 $I$，故 $\overline U=RH$。用两个矩阵相乘得
$$
\overline U=\begin{pmatrix}
\alpha^{-1}&(q-1)\alpha^{-1}\\0&q\alpha
\end{pmatrix}.
$$
它和 $U$ 的行列式都是 $q$，而 $U^{-1}$ 的行列式是 $1/q$；因为 $q>1$，所以不是逆算子。双陪集求和和单个群元素的平移不应混同。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

**练习 28.5 解答。** $\alpha$ 分别为 $1,-1$，且一维子表示都取 $K$ 固定线 $(1,1)$。其上 $H,R,U$ 分别取 $q,\alpha,q\alpha$。$H$ 的迹为 $q-1$，$R$ 的迹为零，$U$ 的迹为 $q\alpha+\alpha^{-1}$。各减去子表示上的标量后得到商线上的 $-1,-\alpha,\alpha$，其中 $\alpha^{-1}=\alpha$。若有一条补线同时被 $H,U$ 保持，它必须是 $H$ 的另一特征线 $\mathbb C(-q,1)$。但 $U(-q,1)$ 的首坐标是 $-q^2\alpha$，若它与 $(-q,1)$ 成比例，则末坐标必须是 $q\alpha$；实际末坐标为 $-q(q-1)\alpha+\alpha$，差为 $(1-q^2)\alpha\ne0$。不存在这样的补线。

</div>

## 第二十九章

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

**练习 29.1 解答。** $w_{\pi/2}=(1,0)$，故 $w_{\pi/2}g=(1,u)$。记 $r=\sqrt{1+u^2}$，则 $r_g=r$、$\sin\theta_g=1/r$、$\cos\theta_g=u/r$。于是
$$
(\pi_s(g)e_n)(\pi/2)
=r^{-(s+1)}\left(\frac{u+i}{r}\right)^n .
$$
因为括号中的复数模为 1，此式也适用于负整数 $n$。若 $u=0$，变回 $e^{in\pi/2}$，可以用这个检查角度是从哪条轴来记的。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

**练习 29.2 解答。** 若 $e_0$ 被实群固定，微分也必须把它杀掉，(29.3) 中 $X_\pm e_0$ 的系数 $(s+1)/2$ 必须为零，即 $s=-1$。反过来 $s=-1$ 时 (29.2) 的长度幂次为零，代入常值 $e_0$ 便确实固定。若 $s=1$，$X_+e_0=e_2$、$X_-e_0=e_{-2}$，所以该向量并不固定。但两条尾部 $n\ge2$、$n\le-2$ 都是子模，商只剩 $e_0$ 的像；$N$ 与两个升降在商中都是零，故平凡类型位于商，不在常值子表示的位置。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

**练习 29.3 解答。** $s=2$ 给 $\ell=3$。两条子模的权集为 $\{3,5,7,\ldots\}$ 与 $\{-3,-5,-7,\ldots\}$，有限商只剩 $-1,1$ 两个权。若有补模，必须含 $e_1$，却有 $X_+e_1=2e_3$，使它与尾子模相交。$s=-2$ 给 $\ell=-1$；此时权 $-1,1$ 自成子模：$X_+e_1=0$、$X_-e_{-1}=0$。另外两条相同的尾权集放到商里才封闭。任何补模须含 $e_3$，但 $X_-e_3=-2e_1$ 会回到中段，矛盾。两个过程虽共享权标签，模结构的方向相反。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

**练习 29.4 解答。** 先降后升与先升后降分别给标量
$$
X_+X_-:\ \frac{(s+1-n)(s-1+n)}4,\qquad
X_-X_+:\ \frac{(s+1+n)(s-1-n)}4 .
$$
二者的差是 $((1+n)^2-(1-n)^2)/4=n$，所以括号就是 $N$。第二个标量乘四后加 $n^2+2n$ 得 $s^2-1$。把 $s$ 换成负数不会改 Casimir 值，在固定奇偶支里也不改全部 $K$ 权及其各一次，但实际升降系数和不变子模的位置可以变化；练习 29.3 的一对子、商正提供了反例。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

**练习 29.5 解答。** $K$ 不变内积中不同权必互相正交；设 $w_n=\|e_n\|^2>0$。因为 $H,S$ 都是实方向，其斜伴随要求 $X_+^*=-X_-$。在 $e_n,e_{n+2}$ 上写出来，条件是
$$
(s+1+n)w_{n+2}=(1+n-s)w_n .
$$
偶支中 $n+1$ 是绝对值至少为 1 的奇数，故 $n+1+s$ 和 $n+1-s$ 同号，均非零。由 $w_0=1$ 逐步向两个方向递推，得到全体正权重。用这些权重把 $e_n$ 声明为正交，所写的等式保证升降的伴随条件；$J$ 对角作用为 $in$，也形式斜伴随。于是 $H=X_++X_-$ 与 $S=i(X_+-X_-)$ 都满足要求。奇支中取 $n=-1$，若 $s\ne0$，等式强制 $w_1=-w_{-1}$，不可能正定。这只在有限权向量上验证了不变型，不声称其完备化的群作用已构造。

</div>

## 第三十章

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

**练习 30.1 解答。** 代入 Cayley 共轭式得到 $\alpha=\cosh t$、$\beta=\sinh t$，两者为实数。因此
$$
\phi_{a_t}(z)=\frac{\cosh(t)z+\sinh(t)}{\sinh(t)z+\cosh(t)},\qquad
j(a_t,z)=\sinh(t)z+\cosh(t).
$$
取 $z=0$ 得 $\tanh t$。分式导数为 $1/j(a_t,z)^2$，在零点是 $\cosh(t)^{-2}=1-\tanh(t)^2$，与 (30.1) 的圆盘权变换一致。表示算子本身用的是逆元 $a_{-t}$，不要将此处的正号直接用于无穷小表示。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

**练习 30.2 解答。** 当 $\ell=3$，(30.3) 给 $v_j=2/((j+1)(j+2))$，故前三项为 $1,1/3,1/6$。一般地 $v_{j+1}/v_j=(j+1)/(\ell+j)$。把 (30.4) 写成单位基，得到
$$
X_+u_j=\sqrt{(j+1)(\ell+j)}\,u_{j+1},\qquad
X_-u_j=-\sqrt{j(\ell+j-1)}\,u_{j-1},
$$
在 $j=0$ 时后式为零。比较 $X_+$ 从 $j$ 到 $j+1$ 与 $X_-$ 从 $j+1$ 回 $j$ 的系数，绝对值相等，符号相反。因此在有限线性组合上 $X_+^*=-X_-$（此处是形式伴随，并未陈述无界闭算子的域）。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

**练习 30.3 解答。** $N1=4\cdot1$，$X_+1=4z$、$X_-z=-1$，所以 $X_-X_+1=-4$。于是 $\Omega1=(16+8-16)1=8$，正是 $s=\ell-1=3$ 的 $s^2-1$。在复共轭表示中常数向量的权变成 $-4$，而 $X_+$ 对应原来的 $X_-$，所以此向量是最高权向量且 $X_+$ 杀零。由 $(-4)^2+2(-4)=8$ 再次得到同一 Casimir 值。这同时说明只看 Casimir 并不能区分这两个方向。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

**练习 30.4 解答。** 按群商测度先积分极角，平方积分是 $\int_0^1(1-r^2)^\ell 2r(1-r^2)^{-2}\,dr$。令 $r=\tanh t$，因 $dr=\cosh(t)^{-2}dt$，测度变为 $2\sinh t\cosh t\,dt$，被积函数里的系数平方变为 $\cosh(t)^{-2\ell}$。再令 $u=\cosh(t)^2$，得
$$
\int_0^\infty \cosh(t)^{-2\ell}\sinh(2t)\,dt
=\int_1^\infty u^{-\ell}\,du
=\frac1{\ell-1}.
$$
当 $\ell=1$，同一个积分是 $\int_1^\infty du/u$，发散；因此不能把前一行有限的结果延伸到这个端点来得到平方可积嵌入。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

**练习 30.5 解答。** 令 $u_j(z)=z^j/\sqrt{v_j}$。在闭子圆盘内，$v_j^{-1}$ 的多项式增长让 $\sum_j u_j(z)\overline{u_j(w)}$ 正常收敛。对固定 $w$，由 $\sum_j|u_j(w)|^2<\infty$，该和作为 $z$ 的函数收敛于 Hilbert 空间。记它为 $K_w$，则内积取在第一变量上线性时，$\langle F,K_w\rangle_\ell=\sum_j\langle F,u_j\rangle_\ell u_j(w)=F(w)$。由 (30.3)，
$$
K_w(z)=\sum_{j\ge0}\binom{\ell+j-1}{j}(z\overline w)^j
=(1-z\overline w)^{-\ell}.
$$
点值泛函范数由 Cauchy–Schwarz 至多为 $\|K_w\|$，取 $F=K_w/\|K_w\|$ 达到。其平方是 $\langle K_w,K_w\rangle_\ell=K_w(w)$，故所求范数是 $(1-|w|^2)^{-\ell/2}$。

</div>

## 第三十一章

[返回章末习题](31_fourier_laplace_and_positive_frequency_discrete_series.md#习题)

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

**解。** 此时面积权是 $y^0=1$。令 $a=1+y$，用 $x=a\tan\theta$ 得
$$
 \int_{\mathbb R}\frac{dx}{(x^2+a^2)^2}
 =a^{-3}\int_{-\pi/2}^{\pi/2}\cos^2\theta\,d\theta
 =\frac{\pi}{2a^3}.
$$
再积 $y$ 从 $0$ 到 $\infty$，结果为 $\pi/4$。圆盘常数 $1$ 的范数为一；式（31.1）说它的范数平方是这里的 $4/\pi$ 倍，确实相符。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

**解。** 用半平面 Gamma 积分得到
$a(\xi)=(-2\pi i)^\ell\Gamma(\ell)^{-1}\xi^{\ell-1}e^{-4\pi\xi}$。按式（31.4），范数平方之比是 $\int_0^\infty \xi^{\ell-1}e^{-8\pi\xi}d\xi$ 与 $\int_0^\infty \xi^{\ell-1}e^{-4\pi\xi}d\xi$ 之比，换变量得 $2^{-\ell}$。直接令 $z=2w$，函数模平方带 $2^{-2\ell}$，权重带 $2^{\ell-2}$，面积带 $2^2$，三者相乘仍是 $2^{-\ell}$。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

**解。** 先作用 $g_t$ 再作用 $n(b)$ 得 $e^{-2\pi ib\xi}F_f(t\xi)$，在 $\xi=1$ 是 $-iF_f(3)$。反顺序得 $e^{-2\pi ibt\xi}F_f(t\xi)$，在同一点是 $iF_f(3)$。乘矩阵有 $g_tn(b)=n(tb)g_t$，后一个式子正是将第一个算式中的 $b$ 换成 $tb$。一般 $L^2$ 坐标只在几乎处处意义下定义；说到点 $1$ 的结果时可例如取连续代表。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

**解。** 直接积分得
$$
 f(z)=\frac{e^{4\pi iz}-e^{2\pi iz}}{2\pi iz}.
$$
在上半平面 $z\ne0$，公式全纯。式（31.4）给 $\|f\|_{\mathcal B_2}^2=(4\pi)^{-1}\int_1^2\xi^{-1}d\xi=\log 2/(4\pi)$。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

**解。** 积分区间有限且指数在 $z$ 的任何紧集上一致受控，故仍可逐次求导，得到全纯函数。其水平切片的平方积分为 $\int_{-2}^{-1}e^{-4\pi y\xi}d\xi$，它至少为 $e^{4\pi y}$（频率区间长一，且 $-\xi\ge1$）。再积 $y^{\ell-2}dy$ 时，无穷大处发散，故不在 $\mathcal B_\ell$。发散并非来自 Fourier 积分定义不良，而是关于高度的加权平方可积条件排除了这一负频率。

</div>

## 第三十二章

[返回章末习题](32_archimedean_whittaker_and_gamma_integrals.md#习题)

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

**解。** 此时 $S=1/2+(4-1)/2=2$，故 $Z_\infty=(2\pi)^{-2}\Gamma(2)=1/(4\pi^2)$。原来的实对角轮廓在 $t=1$ 等于 $e^{-2\pi}$；若归一成 $W_{f_0}(1)=1$，须把向量及全部函数值乘 $e^{2\pi}$，积分随之乘 $e^{2\pi}$。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

**解。** 在 $\eta$ 读取式（31.5）的相位，得 $e^{-2\pi i\eta b}$；在 $g_t$ 上得到 $F_{f_0}(t\eta)=(\eta t)^{\ell/2}e^{-2\pi\eta t}$。在 Mellin 积分中令 $v=\eta t$，$dt/t=dv/v$，原权 $t^{s-1/2}$ 变成 $\eta^{1/2-s}v^{s-1/2}$。故新积分与原积分之比为 $\eta^{1/2-s}$，所给数值得 $1/2$；收敛半平面并未改变。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

**解。** 逐项有
$$
 P_1(S)=1-\frac{2S}{\ell},\qquad
 P_2(S)=1-\frac{4S}{\ell}+\frac{4S(S+1)}{\ell(\ell+1)}.
$$
中心值分别为 $0$ 和 $1/(\ell+1)$。反演 $S\mapsto\ell-S$ 对 $P_1$ 为反号，所以固定点必须是零；对 $P_2$ 为同号，中心并不必为零。实际代入得到非零，说明不能把奇权阶的消失推广到所有向量。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

**解。** 半轴公式去掉共同幂 $t^{\ell/2}$，余下的 $e^{-2\pi t}$ 乘多项式在 $t=0$ 的值为 $1$，因为多项式常数项为 $1$。因此在足够小的 $t$ 上，这个乘积的绝对值上下均有正的常数界，绝对收敛和 $\int_0^1 t^{\Re S-1}dt$ 相同。无穷远仍有指数衰减。将原点处的乘积写为 $1+O(t)$，从积分的 $0<t<1$ 部分减去 $t^{S-1}$，余项在 $\Re S>-1$ 的紧子集上一致收敛、全纯；无穷尾全纯。减掉的项的积分是 $1/S$，所以在 $S=0$ 是单极点，留数为 $1$，无须先把 Gamma 延拓到整个复平面。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

**解。** 在共轭向量空间上把泛函也共轭，其值为旧泛函值的复共轭。故 $e^{-2\pi ib}$ 变为 $e^{2\pi ib}$，右旋转权的相位 $e^{i\ell\theta}$ 变为 $e^{-i\ell\theta}$。而对 $t>0$，原来最低权的 $W_{f_0}(g_t)=t^{\ell/2}e^{-2\pi t}$ 实且为正，共轭后不变。用同一复参数 $s$ 乘相同的 $t^{s-1/2}$ 作 Mellin 积分，就得到同一式（32.2）。共轭的是表示与向量，外加的积分参数未被换成 $\bar s$。

</div>

## 第三十三章

[返回章末习题](33_poincare_series_and_petersson_coefficient_functionals.md#习题)

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

**解。** $m=0$ 时分子是恒等于一的函数，故控制绝对值的分母级数和原先完全一样，在 $k>2$ 时仍局部一致绝对收敛。因分子也在 $\Gamma_\infty$ 下不变，左陪集定义良好；右乘置换和 $j$ 的复合式仍给权 $k$ 变换律。唯一 $c=0$ 的项在 $m=0$ 时是 $1$，余项在 $y\ge1$ 时仍为 $O(y^{1-k})$，故 $q\to0$ 给极限一。在穿孔盘中去掉奇点后，常数项是 $1$ 而不是零，所以这是非尖的模形式。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

**解。** 写 $P_m=\lambda_m\Delta$。内积对第二变量共轭线性，所以 $\langle\Delta,P_m\rangle=\overline{\lambda_m}\|\Delta\|^2$。由系数代表式，$\overline{\lambda_m}\|\Delta\|^2=C_m a_m(\Delta)$。$a_1=1,a_3=252$ 都是实数，$C_m$ 为正，因此 $\lambda_1,\lambda_3$ 都实且 $\lambda_1\ne0$。代入 $C_3/C_1=3^{-11}$ 得
$$
\frac{P_3}{P_1}=\frac{\lambda_3}{\lambda_1}=\frac{252}{3^{11}}=\frac{28}{3^9}.
$$
这次共轭最后不改变数值，是因为这两个系数为实数，而不是因为内积换到第二变量时总可以忽略共轭。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

**解。** 权四满足 $k>2$ 且为偶数，命题 33.1 因而将每个 $P_m$ 放入 $S_4$。因为 $S_4$ 为零空间，所有这样的函数都恒为零。级数的恒等陪集确贡献非零函数 $e(mz)$；但其余项含复数的分母因子和相位，既不构成逐点非负的实数和，也没有能禁止抵消的正性。局部级数的绝对收敛允许重排或积分，不意味着和的模至少等于其中任一项的模。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

**解。** $U$ 以 $e(z)$ 起始，系数为一；$V$ 以 $e(2z)$ 起始，系数也为一。若 $c_1P_1+c_2P_2=0$，先放在与 $V$ 作内积的第二变量中，得到
$$
0=\overline{c_1} C_1 a_1(V)+\overline{c_2}C_2 a_2(V)=\overline{c_2}C_2,
$$
故 $c_2=0$。再与 $U$ 作同样计算，得到 $\overline{c_1}C_1 a_1(U)=\overline{c_1}C_1=0$，故 $c_1=0$。由于维数为二，这两个 Poincaré 级数确实成基；不需要知道 $U$ 的二阶系数。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

**解。** 取 $f=P_m$，定理 33.2 给 $C_m a_m(P_m)=\langle P_m,P_m\rangle=\|P_m\|^2$，而 $C_m>0$。故这个系数是非负实数，且为零等价于 $P_m=0$。对两个指标，
$$
C_m a_m(P_n)=\langle P_n,P_m\rangle
=\overline{\langle P_m,P_n\rangle}
=\overline{C_n a_n(P_m)}.
$$
这里 $C_n$ 是实数；权重 $C_m,C_n$ 取决于探针指向哪一个 Fourier 指标，不是可直接统一删去的常量。

</div>

## 第三十四章

[返回章末习题](34_rankin_selberg_unfolding_and_petersson_norm_residue.md#习题)

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

**解。** 头一项 $e=0$ 是 $\varphi(1)=1$，随后按两条几何级数求和：
$$
1+\sum_{e\ge1}(p^e-p^{e-1})p^{-2es}
=1+(1-p^{-1})\frac{p^{1-2s}}{1-p^{1-2s}}
=\frac{1-p^{-2s}}{1-p^{1-2s}}.
$$
欧拉函数乘法性来自中国剩余定理对单位剩余类的计数。$\operatorname{Re}s>1$ 时，$\varphi(c)\le c$ 使全级数绝对收敛，故可以按唯一素分解将和展开成这些局部因子的乘积。分母的乘积是 $\zeta(2s-1)$，分子的乘积是 $1/\zeta(2s)$，与从除数和算出的结果一致。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

**解。** 设网格步长为 $a>0$，用 $u_j=x+ja$。对区间 $[u_j,u_j+a]$，
$$
\left|h(u_j)-\frac1a\int_{u_j}^{u_j+a}h(u)\,du\right|
\le\frac1a\int_{u_j}^{u_j+a}\int_{u_j}^{u}|h'(v)|\,dv\,du
\le\int_{u_j}^{u_j+a}|h'(v)|\,dv.
$$
右侧将被积的 $v$ 至多对应长度 $a$ 的 $u$ 区间，恰抵消了 $1/a$。这些区间覆盖实轴且仅在端点交叠，故误差总和至多 $\int_{\mathbb R}|h'|$，且左边的网格读数级数也绝对收敛（由均值绝对和及误差总和控制）。对 $c=12$，$\mu(\ell)$ 非零的除数是 $1,2,3,6$，相应主项系数 $12-6-4+2=4$，就是 $\varphi(12)$。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

**解。** 令 $\sigma=\operatorname{Re}s>1$。将相同的正权 $n^{-\sigma-k+1}$ 分成两个平方根，用 Cauchy–Schwarz 得
$$
\sum_n\frac{|a_n(f)\overline{a_n(g)}|}{n^{\sigma+k-1}}
\le
\left(\sum_n\frac{|a_n(f)|^2}{n^{\sigma+k-1}}\right)^{1/2}
\left(\sum_n\frac{|a_n(g)|^2}{n^{\sigma+k-1}}\right)^{1/2}.
$$
命题 34.1 的非负平方情形说明两因子都有限，故混合级数绝对收敛。定理 34.3 给 $s=1$ 附近至多简单极点；若 $\langle f,g\rangle=0$，留数为零，该点的唯一可能负幂项消失，所以全纯。这个论证不需要任何逐项的相消，也不声称每个混合系数为零。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

**解。** 因 $|b_n|^2=|a_n(f)|^2n^{-(k-1)}$，新级数恰等于 $D_{f,f}(s)$。故
$$
\operatorname*{Res}_{s=1}\sum_n |b_n|^2n^{-s}
=\frac{3(4\pi)^k}{\pi\Gamma(k)}\|f\|^2,\qquad
\|f\|^2=\frac{\pi\Gamma(k)}{3(4\pi)^k}\operatorname*{Res}_{s=1}D_{f,f}(s).
$$
展开中竖向积分的被积幂是 $y^{s+k-2}$，所以 Gamma 参数是 $s+k-1$，在 $s=1$ 恰为 $k$。$\Gamma(k-1)$ 是上一章不带 $y^s$ 权重时的另一个积分，不能挪到这里。$f\ne0$ 使范数与留数均严格正。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

**解。** 在 $\operatorname{Re}s>1$ 直接拆项得
$$
\sum_{n\ge1}c_n n^{-s}=\zeta(s)+\sum_{j\ge1}2^{-j(s-3/4)}.
$$
附加项是几何级数，在 $\operatorname{Re}s>3/4$ 局部一致收敛，故在 $s=1$ 附近全纯。只有 $\zeta(s)$ 贡献简单极点和留数一。但在 $n=2^j$，$c_n=1+2^{3j/4}$ 可以任意大。因此即使非负系数级数有同样的简单极点和留数，稀疏位置也可承担很大的单项。这个例子并不是说原尖点形式的系数任意，而是说明只用留数这一条读数，不能推出逐点上界。

</div>


## 第三十五章

[返回章末习题](35_cusp_paths_and_period_polynomial_relations.md#习题)

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

**解。** $S$ 的分式是 $-1/X$，分母为 $X$；$R$ 的分式是 $(X-1)/X$，分母也是 $X$；而 $R^2=\begin{pmatrix}0&-1\\1&-1\end{pmatrix}$。因此
$$
P|S=X^2,\qquad P|R=X^2(X-1)^2,\qquad P|R^2=(X-1)^2.
$$
将 $X^2(X-1)^2$ 再作用 $R$，就是
$$
X^4\left(\frac{X-1}{X}\right)^2
\left(\frac{X-1}{X}-1\right)^2=(X-1)^2,
$$
与 $P|R^2$ 一致。分式中有时出现零分母，但这里取齐次代入所得的多项式值，例如 $(P|R)(0)=0$、$(P|R^2)(1)=0$，而非先代入分式。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

**解。** 对 $\gamma=\begin{pmatrix}1&0\\2&1\end{pmatrix}$，(35.1) 将尾部积分换成
$$
\int f(z)\big((1-2X)z-X\big)^m\,dz .
$$
在 $X=1/2$ 时这正是 $(-1/2)^m f(z)\,dz$；$m$ 偶，所以该常因子亦可写作 $2^{-m}$。如果把 $\gamma$ 改为 $\gamma T^3$，则对给定高度要比较两点 $\gamma(iy)$ 和 $\gamma(3+iy)$ 的原函数值。换回 $z=x+iy$、$0\le x\le3$ 的线段后，长度为 $3$，每个系数的被积值被 $O((1+y)^m e^{-2\pi y})$ 控制，所以差趋于零。这个估计在多项式展开后逐个系数成立，并不只说明 $X=1/2$ 的特值。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

**解。** $T^{-n}$ 固定 $\infty$，故 $C_f(T^n)=I_f(\infty,\infty;\,\cdot)=0$。又 $C_f(S)=r_f$。先展开 $C_f(T^{-3}S)=r_f$，所以
$$
C_f(T^{-3}ST^2)=r_f|T^2=r_f(X+2).
$$
由 $(T^{-3}ST^2)^{-1}\infty=-2$，这是从 $-2$ 到 $\infty$ 的积分，按平移应该正是 $r_f|T^2$，与上式一致。另一个字给
$$
C_f(ST^2S)=C_f(S)|T^2S+C_f(T^2S)
=r_f|T^2S+r_f=X^m r_f(2-1/X)+r_f(X).
$$
最后同样按多项式解释。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

**解。** 可取
$$
\gamma_1=\begin{pmatrix}1&0\\2&1\end{pmatrix},\qquad
\gamma_2=\begin{pmatrix}2&1\\3&2\end{pmatrix}.
$$
它们的行列式都是一，分别把 $(0,\infty)$ 送到 $(0,1/2)$ 和 $(1/2,2/3)$。由换元 (35.2)，两段分别对应 $r_f|\gamma_1^{-1}$ 和 $r_f|\gamma_2^{-1}$，不是作用原矩阵。由于
$$
\gamma_1^{-1}=\begin{pmatrix}1&0\\-2&1\end{pmatrix},
\qquad
\gamma_2^{-1}=\begin{pmatrix}2&-1\\-3&2\end{pmatrix},
$$
两段同向相加给
$$
I_f(0,2/3;X)
=(1-2X)^m r_f\!\left(\frac{X}{1-2X}\right)
 +(2-3X)^m r_f\!\left(\frac{2X-1}{2-3X}\right).
$$
两项应各自展开成多项式，所以在 $X=1/2,2/3$ 均无极点。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

**解。** 写 $P=a+bX+cX^2$。$P|S=aX^2-bX+c$，所以第一式给 $c=-a$。对 $P_0=1-X^2$，有
$$
P_0|R=X^2-(X-1)^2,\qquad P_0|R^2=(X-1)^2-1,
$$
与 $P_0$ 相加为零。对 $X$，两项是 $X|R=X(X-1)$、$X|R^2=1-X$，故 $X+X|R+X|R^2=X^2-X+1\ne0$。第二式因此恰要求 $b=0$，全部解为 $a(1-X^2)$。这里 $m=2$ 对应 $k=4$，第十八章证明 $S_4=0$，所以实际的尖点周期多项式只有零；例如 $1-X^2$ 就是一个形式解而非尖点形式的周期多项式。

</div>

## 第三十六章

[返回章末习题](36_critical_mellin_values_and_delta_period_ratios.md#习题)

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

**解。** 记 $p_\ell=[X^\ell]r_f$，$\ell=m+1-s$，于是 $s=m-\ell+1$、$k-s=\ell+1$。第一条 Manin 关系给 $p_\ell=-(-1)^{m-\ell}p_{m-\ell}=-(-1)^\ell p_{m-\ell}$，而 (36.1) 给
$$
p_\ell=\binom m\ell(-1)^\ell i^s\Lambda(f,s),\qquad
p_{m-\ell}=\binom m\ell(-1)^\ell i^{k-s}\Lambda(f,k-s).
$$
消去二项式系数可得 $\Lambda(f,s)=-(-1)^\ell i^{k-2s}\Lambda(f,k-s)$。代入 $s=k-1-\ell$ 后，因子化成 $i^{-k}=i^k$。这里只有次数 $0,\ldots,m$ 的系数可取，因而只得到有限个整数参数等式；不能拿有限点使用全纯函数的恒等定理。第十四章的 Mellin 反演证明才给任意复参数的等式。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

**解。** 按命题 36.1 证明中的比值，多项式为
$$
4X^9-25X^7+42X^5-25X^3+4X
=X(X^2-1)^2(4X^2-1)(X^2-4).
$$
为核对，先乘 $(4Z-1)(Z-4)=4Z^2-17Z+4$，再乘 $(Z-1)^2$ 得 $4Z^4-25Z^3+42Z^2-25Z+4$，取 $Z=X^2$ 即是。根为 $0,\pm1,\pm\tfrac12,\pm2$，其中 $\pm1$ 各二重。它们限制的是由几个不同临界值拼出的多项式在变量 $X$ 上的零点。$X$ 并非完备函数的复参数 $s$；事实上该处用到的 $\Lambda(\Delta,2),\Lambda(\Delta,4),\Lambda(\Delta,6)$ 都严格正。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

**解。** 第一关系对偶次数的单项式给 $p_j=-p_{10-j}$，故可用题给三项表示。$\mathcal R(1-X^{10})=0$，可由 $R,R^2$ 的作用直接相消。对 $j=2,4,6,8$，贡献一次项的只有 $X^j|R^2=(X-1)^{10-j}$，其一次项系数为 $-(10-j)$。所以第二、三基多项式的一次项分别为 $-8+2=-6$、$-6+4=-2$。由 $\mathcal R(P)=0$ 得 $-6b-2c=0$，即 $c=-3b$。再取 (36.1) 的两项，
$$
-b=[X^8]r_\Delta=-45i\Lambda(\Delta,3),\qquad
-c=[X^6]r_\Delta=210i\Lambda(\Delta,5).
$$
因此 $210\Lambda(\Delta,5)=135\Lambda(\Delta,3)$，除以正的 $\Lambda(\Delta,3)$ 得 $9/14$。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

**解。** 两个商要补回各自不同的 Gamma 因子：
$$
\frac{L(\Delta,4)}{L(\Delta,2)}
=\frac{25}{48}(2\pi)^2\frac{\Gamma(2)}{\Gamma(4)}
=\frac{25\pi^2}{72},\qquad
\frac{L(\Delta,6)}{L(\Delta,2)}
=\frac5{12}(2\pi)^4\frac{\Gamma(2)}{\Gamma(6)}
=\frac{\pi^4}{18}.
$$
这里 $\Gamma(2)=1$、$\Gamma(4)=6$、$\Gamma(6)=120$。在第十四章已证明的 Dirichlet 级数绝对收敛半平面 $\Re(s)>7$，$\Lambda(\Delta,s)$ 是该级数乘无穷因子；再用 Mellin 表达式把它延拓。上面的实正整数处，以 $L(\Delta,s)=(2\pi)^s\Lambda(\Delta,s)/\Gamma(s)$ 取其延拓值，不需要主张原串在 $s=2$ 能够直接逐项相加。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

**解。** 设 $Q=1-X^{10}$，则 $Q|S=X^{10}-1$、$Q|R=X^{10}-(X-1)^{10}$、$Q|R^2=(X-1)^{10}-1$，两式相消。按 (36.1)，次数 $10$ 和 $0$ 分别读出 $\Lambda(\Delta,1)$ 和 $\Lambda(\Delta,11)$；例如加 $itQ$（$t$ 实）后二者的形式读数都减 $t$，而其他读数都保持不变。因此两条关系容许保持 $\Lambda(\Delta,3)$ 而改变 $\Lambda(\Delta,1)$。但第十八章已证明 $S_{12}$ 仅由 $\Delta$ 张成；固定非零的 $\Lambda(\Delta,3)$ 就固定该形式的倍数。若 $t\ne0$，所得改动不可能来自另一份权十二尖点形式。这显示两条关系可以推比，却不能当作解析来源的充分条件。

</div>


## 第三十七章

[返回第三十七章](37_complex_affine_grassmannian_and_a_length_two_quadric.md)

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

**解 37.1。** 在第一图，$L=\mathcal O(e_1+be_2)\oplus\mathcal O(te_2)$；它含 $te_1=t(e_1+be_2)-bte_2$，并且模 $tL_0$ 的像恰是该线。在第二图，取 $\mathcal O(ae_1+e_2)\oplus\mathcal O(te_1)$。当 $b\ne0$ 时 $a=1/b$，两个首向量相差单位 $b$，而两组都含 $tL_0$；同一条模 $t$ 的线只有一个取原像的格，所以给同一个 $L$。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

**解 37.2。** 在重叠处 $l'=l/b$，故 $a=1/b$。把第一图的 $l+tu$ 整体除以 $b$，其一次部分为 $(0,c/b)$；在行 $l'$ 方向减去 $(c/b)l'$ 不改变模 $\ell$ 的类，得到 $(-c/b^2,0)$。于是 $c'=-c/b^2$，恰是切向坐标按 $a=1/b$ 求导得到的过渡。$\operatorname{Hom}(\ell,V/\ell)$ 是 $\mathbf P^1$ 的切丛，次数二；这里直接核对了正二而非负二的符号。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

**解 37.3。** 第一格模掉 $t^2L_0$ 后给 $\langle e_1,te_1\rangle$，只有 $p_{13}$ 非零，故点为 $[1:0:0:0]$。而 $tL_0$ 对应 $\langle te_1,te_2\rangle$，只有 $p_{34}$ 非零，给锥顶 $[0:0:0:1]$。第一格的商在 $e_2$ 方向有 $\mathcal O/t^2$，其中 $t$ 作用非零；第二格的商由两个 $\mathcal O/t$ 组成，$t$ 作用为零。这是 $\mathcal O$-模同构不变量，因此不能被 $GL_2(\mathcal O)$ 互换。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

**解 37.4。** 在 $D=1$，唯一方程 $AC-B^2$ 无一次项，所以锥顶的极大理想模平方有独立类 $A,B,C$，切空间三维。非零方程的主理想在三维正则局部环中高度一，故超曲面的局部维数为二。在不变环中，单项式 $u_0^iv_0^j$ 恰在 $i+j$ 偶数时不变；若两指数均为偶数，用 $u_0^2,v_0^2$ 表示，若均为奇数，再乘一个 $u_0v_0$。三生成元有 $B^2=AC$ 的关系；用它将候选商的基写作 $A^a C^b B^\epsilon$、$\epsilon=0,1$，像为两指数都具有奇偶性 $\epsilon$ 的不同单项式，线性独立。因此没有额外关系。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

**解 37.5。** 乘 $t$ 将初等因子的两个指数各加一，$(2,0)$ 变 $(3,1)$，$(1,1)$ 变 $(2,2)$，余长度从二变四。更直接地，$L_0/tL_0$ 长二，$tL_0/tL$ 与 $L_0/L$ 同构，亦长二，总长四。乘 $t$ 在窗口上把原闭包同构到长度四且位于 $tL_0$ 中的这个子闭包；反向除以 $t$，恢复原格。新锥顶为 $t^2L_0$，并未声称所有长度四格都在此子闭包。

</div>

## 第三十八章

[返回第三十八章](38_minuscule_convolution_and_geometric_satake_for_gl2.md)

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

**解 38.1。** 在第一情形，$L_0/L_2$ 由 $e_1$ 的类生成并满足 $t^2=0$，唯一的一维稳定子模由 $te_1$ 生成。所以 $L_1=L_2+tL_0=t\mathcal Oe_1\oplus\mathcal Oe_2$。若 $L_2=tL_0$，则商为 $V=\mathbb C^2$ 且 $t=0$，每条线都稳定。中间格恰为这些线的原像，因此得到完整的 $\mathbf P(V)$。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

**解 38.2。** 例外截面选正次数的 $\mathcal O(1)$ 子线，是重言子线到负次数 $\mathcal O(-1)$ 分量的投影为零的地方，故除子类为 $\xi-h$。由射影丛公式，$h^2=0$、$\int_{\mathcal Y}\xi h=1$；丛的第一、第二 Chern 类都为零，所以 $\xi^2=0$。于是
$$
 \int_{\mathcal Y}(\xi-h)^2=-2\int_{\mathcal Y}\xi h=-2.
$$
若选负次数子线，会得到 $\xi+h$、自交 $+2$；被压缩的是正次数子线，原因是 $L_2/tL_1=tV/t\ell$ 对应商线。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

**解 38.3。** 开层纤维维数零、余维零；锥顶的纤维为一维、余维二，满足等号 $2\dim\pi^{-1}(o)=\operatorname{codim}(o)$，所以是半小而非要求在非开层严格小于的小映射。普通上同调 Poincaré 多项式由射影丛算成 $1+2z^2+z^4$。复形 $R\pi_*\mathbb Q[2]$ 的总超上同调次数 $r$ 是 $\mathcal Y$ 的通常次数 $r+2$；点层只在 $r=0$ 有一维，所以从通常次数二减去一维。交叉上同调多项式遂为 $1+z^2+z^4$。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

**解 38.4。** 标准表示两条权线的权为 $u,v$。对称平方由两条基向量的平方和一个对称混合项生成，特征标是 $u^2+uv+v^2$；交替平方只有一个楔积基，特征标 $uv$。相加得 $u^2+2uv+v^2=(u+v)^2$。几何侧 $IC_{Q_2}$ 的总超上同调由上题是三维，点层是一维，合计四维，和两个标准表示的张量平方相符。维数核对并不代替卷积分解的证明。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

**解 38.5。** 商的链环是 $\mathbb{RP}^3$。它每个次数 $0$ 至 $3$ 有一个胞腔，整数胞腔微分在偶数正次数乘 $2$，奇数次数为零。有理系数下乘二可逆，故只有次数零与三各一维。模二时这些微分全部为零，次数 $0,1,2,3$ 均为一维。于是同一个锥顶在不同系数下的局部上同调已不相同，且例外交叉数 $-2$ 在模二中变为零。不能把依赖有理半小分解及其非退化配对的结论直接搬到模二；若要算模二推前，须另外分析。

</div>


## 第三十九章

[返回第三十九章](39_jacobian_periods_and_rank_one_local_systems.md)

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

**解 39.1。** (39.1) 将 $u+\Omega v$ 识别为 $\sum_i u_i a_i+\sum_i v_i b_i$，所以
$$
 \overline\chi(u+\Omega v)=2^{u_1}3^{u_2}(-1)^{v_1}5^{v_2}.
$$
代入得 $2^2\cdot3^{-1}\cdot(-1)^{-3}\cdot5=-20/3$。这里的整数是相对于一组周期格基的坐标；没有把全纯积分值本身拿来作为幂指数。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

**解 39.2。** 把 (39.2) 拉回 $(w,c):J\to J\times J$，得 $T_c^*L\simeq L\otimes\underline{L_c}$，其中 $\underline{L_c}$ 是以 $L$ 在 $c$ 的纤维为值的常值线。由于这条线的 monodromy 为一，两份局部系统的字符相同。要将右边进一步与 $L$ 明确同构，必须选 $L_c\simeq\mathbb C$；改选另一份标架会乘非零常数。故可以说同构类不变，不能无选择地指定那一个标量同构。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

**解 39.3。** 倍乘在覆盖 $\mathbb C^g$ 上是 $w\mapsto rw$，故格上的基本群同态为 $\lambda\mapsto r\lambda$。拉回字符为
$$
 \overline\chi(r\lambda)=\overline\chi(\lambda)^r .
$$
因此 $r=-1$ 得对偶线 $L^\vee$，$r=0$ 得以 $L_0$ 为纤维的常值线（此处 $L_0$ 指 $L$ 在环面零点的纤维），$r=2$ 得 $L^{\otimes2}$。用 (39.2) 拉回对角线，也能直接得到最后一个同构。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

**解 39.4。** 按 (39.3) 的等变系数约定，$\alpha_1=1/2$，其他三个数是 $1$。按 $(a_1,b_1,a_2,b_2)$ 排列上链坐标，$\operatorname{im}\delta^0$ 是第一坐标轴；$\delta^1$ 只取第二个坐标乘 $-1/2$，故其核为第二坐标为零。于是 $H^1(X;E)$ 可取 $a_2,b_2$ 所对应坐标的两个类为基。$J$ 的第一个圆因子有非平凡字符，其两项胞腔复形可缩，故 $H^1(J;L)=0$（其余次数也为零）。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

**解 39.5。** 闭的连通有向曲面有一维顶次上同调，或直接从 (39.3) 中所有字符取 $1$ 得 $\dim H^2(X;\mathbb C)=1$。亏格二的 $J$ 实拓扑是四维环面，四个一次生成元的两两外积给 $\binom42=6$ 个独立的二次类。积分只使一维整数同调同构；二次上同调还取决于哪些一次类的杯积非零，以及胞腔怎样附着，所以不要求这两个维数相同。

</div>

## 第四十章

[返回第四十章](40_picard_hecke_eigen_local_systems_and_symmetric_powers.md)

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

**解 40.1。** 令 $e=\sum_i m_i$，修改映射记为 $h:X^r\times\operatorname{Pic}^d(X)\to\operatorname{Pic}^{d+e}(X)$。由除子相加，
$$
 j_{d+e}\bigl(M(\textstyle\sum_i m_ip_i)\bigr)
  =j_d(M)+\sum_i m_i A_0(p_i).
$$
将乘法与整数倍乘拉回，得
$$
 h^*\mathcal F_{d+e}\simeq
 \left(\mathop{\boxtimes}_{i=1}^r E^{\otimes m_i}\right)\boxtimes\mathcal F_d .
$$
若 $m_i=0$ 给单位常值线，若 $m_i<0$ 则按 $(E^\vee)^{\otimes |m_i|}$ 理解。这与一次删点时出现 $E^\vee$ 的计算一致。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

**解 40.2。** 由 (40.1)，加点底图上的两条路在 Jacobian 的格中相加。点路的格坐标为 $(2,1)$，线丛路为 $(-1,2)$，和为 $(1,3)$。故 monodromy 是 $2^1(-1)^3=-2$。也可按 (40.2) 先算点路的 $2^2(-1)^1=-4$，再乘线丛路的 $2^{-1}(-1)^2=1/2$，得到同样的 $-2$。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

**解 40.3。** 沿 $p\mapsto3p$，$a_3$ 的复合是 $3A_0$，拉回为 $E^{\otimes3}$，按题设平凡。沿 $p\mapsto p+2p_0$，$a_3$ 的复合只有一份 $A_0(p)$，因为 $A_0(p_0)=0$，拉回恰是 $E$，非平凡。若 $E^{(3)}$ 本身平凡，第二个拉回也必平凡，故不可能。只考查所有点同时运动的对角线会遗漏移动单个点的字符。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

**解 40.4。** $\deg K_X=4$，所以 $\deg(K_X\otimes M^{-1})=-1$，没有非零全纯截面。由 Riemann–Roch 得 $h^0(M)=5+1-3=3$，其非零截面模常数形成 $\mathbb P^2$，即有效除子纤维。因为 $E^{(5)}=u_5^*\mathcal F_5$，限制到某条纤维就是以 $\mathcal F_5|_M$ 为值的常值线。仅知纤维维数为二不能证明另一个系统能下降，比如积投影的纤维可以是曲线与 $\mathbf P^1$ 的积，同为二维却可能有非平凡 monodromy；在本题中下降由加法映射的因子分解具体给出。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

**解 40.5。** 记 $c=\mathcal O_X(p_0-p_1)$，则两份常值因子是 $L_{(d+1)c}$ 与 $L_{dc}$。由 (39.2) 有
$$
 L_{(d+1)c}\simeq L_c\otimes L_{dc}.
$$
而点的 Abel–Jacobi 映射也平移 $c$，故把新的点拉回系统与旧的比较时，多出的正是 $\underline{L_c}$。所以在 (40.2) 左侧多张量 $L_{(d+1)c}$，在右侧分别多张量 $L_c$ 和 $L_{dc}$；它们由上式乘成同一份。这是归一改变而非字符改变，若选了常值线的平凡化，则还应遵守这一乘法关系。

</div>

## 第四十一章

### 双 Jordan 块的完整旗标

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

**解 41.1。** 在第一个商中，分开取 $\bar e_3\mapsto\bar e_2\mapsto0$ 和 $\bar f_2\mapsto\bar f_1\mapsto0$，两链合为一组基，块长 $(2,2)$。在第二个商中，$\bar e_3\mapsto\bar e_2\mapsto\bar e_1\mapsto0$ 是长链，而 $\bar f_2+2\bar e_2\mapsto\bar f_1+2\bar e_1=0$ 是独立的短链。用固定 $e_j$、把 $f_j$ 送到 $f_j+2e_j$ 的可逆线性变换，和 $N$ 交换并把 $\langle f_1\rangle$ 送到新的直线，所以它诱导第二个商与原点商的同型；逆变换的系数是 $-2$。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

**解 41.2。** 先由 $P_{1,1}=1+q$、$P_{2,1}=1+2q$ 得 $P_{2,2}=1+3q+2q^2$；另外 $P_{3,1}=1+3q$。所以
$$
 P_{3,2}=P_{2,2}+qP_{3,1}=1+4q+5q^2,\qquad
 P_{3,3}=(1+q)P_{3,2}=1+5q+9q^2+5q^3.
$$
最后一个纤维的 $H^2$ 为五维，最高维分量有五个，复维数都是三。$H^2$ 维数和最高维分量数在这组数字里碰巧相同，两个结论读自不同系数。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

**解 41.3。** 奇数次数为零，Euler 示性数是全部偶数次数维数的和，即 $P_{a,b}(1)$。用式 (41.4) 把相邻项消去，得到
$$
   P_{a,b}(1)=\sum_{j=0}^{b}\left(\binom{a+b}{j}-\binom{a+b}{j-1}\right)
             =\binom{a+b}{b}.
$$
$q$ 记录次数的一半，$\left. q^j\right|_{q=-1}=(-1)^j$ 并不是 Euler 和中的 $(-1)^{2j}=1$。例如 $P_{2,1}(-1)=-1$，但真正的 Euler 示性数是 $3$，也等于两条球面各给 $2$ 再扣除共有点的 $1$。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

**解 41.4。** $a=1$ 时 $N=0$，线任意，纤维就是一条 $\mathbf P^1$。设 $a\ge2$，闭纤维 $\mathcal B_{a-1,1}$ 按归纳由 $a-1$ 条射影直线组成。若第一条线 $\ell$ 不同于 $\langle e_1\rangle$，商 $M/\ell$ 是单块，唯一旗标的第 $i$ 级为 $\ell+\langle e_1,\ldots,e_{i-1}\rangle$。当 $i\ge2$，该空间都等于 $\langle e_1,\ldots,e_{i-1},f_1\rangle$，与 $\ell$ 无关。故整个开部分的闭包含于固定 $F_2,\ldots,F_{a+1}$ 的那一条 $\mathbf P(\ker N)$；反过来，$\ell=\langle e_1\rangle$ 也给合法旗标，故闭包恰为该射影直线。它不是闭纤维中的分量。两部分都已经被这些一维闭不可约子簇覆盖，每一条都是分量，合计 $a$ 条。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

**解 41.5。** 总路径数为 $\binom{a+b}{b}$。若 $b=0$，全都合格。否则，对于首次落到高度 $-1$ 的不合格路径，把直到该步为止的所有上下步交换。反射的前缀原先比上步多一个下步，所以反射后整条路径有 $a+1$ 个上步、$b-1$ 个下步。反过来，这样的任意路径终点高度为 $a-b+2\ge2$，必有第一次到达高度 $+1$；反射该前缀还原原路径。这给出 $\binom{a+b}{b-1}$ 条不合格路径，差值正是 $m(a,b)$。反射论证只给路径集合的基数，并没有给出从一条路径到某个几何不可约分量的映射。

</div>

## 第四十二章

### 迭代格修改的卷积

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

**解 42.1。** 商为 $(\mathcal O/t^2)^2$，乘 $t$ 的 Jordan 类型是 $(2,2)$。把格链反向取商得到 $\mathcal B_{2,2}$，反过来取原像，不遗失中间格。它的复维数为 $2$，全部奇数次数上同调为零，最高维分量数为 $\binom42-\binom41=2$。其 $P(q)=1+3q+2q^2$，因此既在不可约分量数也在有理 Betti 数上不同于一座 $\mathbf P^2$，后者的多项式为 $1+q+q^2$。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

**解 42.2。** 当 $w_0\ne0$，在模 $t^2$ 意义下
$$
        (w_0+w_1t)^{-1}=w_0^{-1}-w_0^{-2}w_1t.
$$
直接相乘，常数项为 $1$，一次项抵消，二次项在商环为零。这是把 $(1,w)$ 乘单位 $w^{-1}$ 后变成 $(w^{-1},1)$ 的换图。取多项式提升 $\widetilde w=w_0+w_1t$，矩阵 $\left(\begin{smallmatrix}1&\widetilde w\\0&1\end{smallmatrix}\right)$ 的第一分量恰是原行作用的提升；所以原核被它送到 $t^2\mathcal O\oplus\mathcal O$，由可逆性知是等号。对 $(3,1)$，末格先除 $t$ 得此循环核，乘回 $t$ 后的标准格是 $t^3\mathcal O\oplus t\mathcal O$。轨道两图各是 $\mathbb A^2$，余维为 $2$，各纤维同型于 $\mathcal B_{3,1}$。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

**解 42.3。** 三个类型 $(5,0),(4,1),(3,2)$ 的轨道维数依次为 $5,3,1$，纤维维数依次为 $0,1,2$。最高维分量数是 $1,\ 5-1=4,\ 10-5=5$。于是得到一份 $\operatorname{Sym}^5 V$、四份 $\operatorname{Sym}^3 V\otimes\det$ 和五份 $V\otimes\det^2$。对二维空间，$\dim\operatorname{Sym}^jV=j+1$，故总维数为 $6+4\cdot4+5\cdot2=32=2^5$。行列式扭转是张量上一维表示，不改维数。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

**解 42.4。** 在 $u^6,u^5v,u^4v^2,u^3v^3$ 上总权重数依次是 $1,6,15,20$。最高权 $(6-b,b)$ 的不可约表示从 $u^{6-b}v^b$ 起，每一步增加一个 $v$ 次数；在这四个位置内，该表示出现的每个权均重数一。故逐级相减，得四种类型的重数 $1,5,9,5$。前三种在 $\mathrm{SL}_2$ 上分别成为 $\operatorname{Sym}^6V,\operatorname{Sym}^4V,\operatorname{Sym}^2V$，均非平凡。最后一种有五份 $\det^3$，在 $\mathrm{SL}_2$ 上恰为五份平凡表示。维数复核为 $7+25+27+5=64$。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

**解 42.5。** $\mathcal S_{4,2}$ 维数为 $2$，轨道上所有纤维都为 $\mathcal B_{4,2}$，维数恒为 $2$。真闭代数子簇的光滑部分维数至多为 $1$，因为轨道不可约。若小层是一维，其全空间余维为 $6-1=5$，而两倍纤维维数是 $4<5$；若小层是零维，余维再增到 $6$，同样严格。半小分解只在等号处加项，故小层不会单独贡献；原轨道的稠密开层仍以同一局部系统产生原项。

</div>

## 第四十三章

### 吸引胞腔的一列坐标

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

**解 43.1。** 要使第二坐标为零，第二个生成元的系数必须为零，故第一轴交是 $t^3\mathcal Oe_1$。投影为 $t^2\mathcal O e_2$，所以 $(i,j)=(3,2)$，余长度为 $5$。减去第一生成元之后，第二坐标对应的规范多项式为 $h=1+2t$。它经 $\lambda(s)$ 作用被换为 $s(1+2t)$，极限为对角格 $(t^3e_1,t^2e_2)$ 所生成的格。初始格的生成矩阵存在单位元且行列式为 $t^5$，故较小的初等指数是零，较大的是五，即类型 $(5,0)$。它与对角极限格的类型 $(3,2)$ 不同。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

**解 43.2。** 设 $v_t(0)=+\infty$。生成矩阵的全部一阶子式生成的理想是 $(t^i,t^j,h)$，其 $t$ 指数为 $\nu=\min(i,j,v_t(h))$。初等因子形中，这个理想由较小的对角因子生成，故较小指数为 $\nu$；行列式固定为 $t^{i+j}$，所以较大指数为 $i+j-\nu$。对 $(3,2)$ 的三个多项式，分别得到 $(5,0),(3,2),(3,2)$。后两格不同，因为多项式 $t^2$ 与 $0$ 模 $t^3$ 不同，与规范形唯一性矛盾的唯一情形才会是同一个格。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

**解 43.3。** $i=0,1,2,3$ 时，胞腔维数分别是 $0,1,2,3$，对角格分别由 $(e_1,t^3e_2),(te_1,t^2e_2),(t^2e_1,te_2),(t^3e_1,e_2)$ 生成。每个胞腔给自己的两倍维数那一项一维，闭铺砌保证奇次全部为零，因此只有次数 $0,2,4,6$ 一维。Euler 示性数为 $4$。不能通过把胞腔当作互相独立的拓扑连通分支来得到这些 Betti 数；实际用的是闭开长正合列。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

**解 43.4。** 交换两个坐标向量把原作用共轭为新作用。固定同一个对角格时，先交换到新坐标的指数 $(j,i)$，再用式 (43.2) 生成
$$
       \big\langle t^je_2,\ h'(t)e_2+t^ie_1\big\rangle,\qquad \deg h'<j .
$$
新作用将 $h'$ 换成 $s h'$，所以吸向原来那一个对角格。原吸引胞腔维数是 $i$，新吸引胞腔维数是 $j$；即使固定点不变，也不必有相同维数。例如 $(i,j)=(2,0)$ 时，原胞腔是一个仿射平面，新胞腔只有该点。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

**解 43.5。** 对 $r=4$，格属于 $tX_2$ 当且仅当它包含在 $tL_0$ 中：若包含，除以 $t$ 后余长度减二，成为 $X_2$ 的格。规范式 (43.2) 的两生成元都在 $tL_0$ 中，等价于 $i,j\ge1$ 及 $h\equiv0\bmod t$。对 $(1,3)$，$h$ 是常数，只可为零，故交为一点；对 $(2,2)$，$h=h_1t$，得到仿射直线；对 $(0,4)$，第一生成元是 $e_1$，不在 $tL_0$，故交为空。前两个非空交的复维数依次为 $0,1$。

</div>

## 第四十四章

### 格链的字词铺砌与权

<div data-mb-solution="ch44-ex01-answer" data-mb-for="ch44-ex01">

**解 44.1。** 对 AAB，前两步在第一轴指数依次为 $0,1$ 时加上 $c,dt$，故 B 前是 $h=c+dt$。B 乘 $t$ 并模 $t^2$，最后为 $ct$，丢掉 $d$。对 ABA，第一次 A 得 $c$，继而 B 乘 $t$ 并模 $t$，留下零；第二次 A 在指数 $1$ 时加上 $dt$，最后为 $dt$，丢掉 $c$。对 BAA，最初 B 后仍为零，两个 A 依次加 $c,dt$，最后为 $c+dt$，没有丢参数。三种字词各有两维参数，但到末格胞腔的映射不必同型。

</div>

<div data-mb-solution="ch44-ex02-answer" data-mb-for="ch44-ex02">

**解 44.2。** ABBA 的前缀 A 数为 $(1,1,1,2)$，BAAB 的为 $(0,1,2,2)$；第一项前者较大，第三项前者较小，故不可比。其同时下界须有前缀 A 数逐项不超过 $(0,1,1,2)$，即首字母是 B 且第三位为止只有一个 A 或没有更多。六个候选中只有 BABA、BBAA 满足条件。这个并由每一步 $\alpha_m$ 不超过相应上界的条件切出，故是闭集，即两个主下闭集合各自对应闭集的交。

</div>

<div data-mb-solution="ch44-ex03-answer" data-mb-for="ch44-ex03">

**解 44.3。** 三个 A 与两个 B 给 $\binom53=10$ 个三维胞腔，故格链常值层普通紧支撑群只在次数 $6$ 非零，维数十。移位 $[5]$ 后，卷积在该吸引胞腔上的超上同调次数是 $6-5=1$。三个类型 $(5,0),(4,1),(3,2)$ 对应 $b=0,1,2$；后两类的非空交分别除以 $t$、$t^2$，得到 $(2,1)$ 的吸引胞腔于 $X_3$、$(1,0)$ 的吸引胞腔于 $X_1$，都在超上同调次数 $1$ 给每份一维。重数分别为 $4,5$，剩下第一类一维。故贡献为 $1+4+5=10$。

</div>

<div data-mb-solution="ch44-ex04-answer" data-mb-for="ch44-ex04">

**解 44.4。** 闭包是 $t^2X_1$，交非空要求 $i,j\ge2$ 且 $i+j=5$，只有 $(3,2),(2,3)$。在交上除以 $t^2$，分别送到 $X_1$ 的吸引胞腔 $(1,0),(0,1)$。因为 $X_1$ 的交叉上同调复形规范在次数 $-1$ 放常值层，仿射直线平移后只在超上同调次数 $1$ 给一维，点则只在超上同调次数 $-1$ 给一维。这也是定理 44.1 的两端。这个闭包项在卷积中有**五份副本**，但本题对的是一份 $IC$，所以各为一维。

</div>

<div data-mb-solution="ch44-ex05-answer" data-mb-for="ch44-ex05">

**解 44.5。** 对 AB，A 后参数 $h=c$，B 乘 $t$ 再模 $t$，给末格 $h=0$，故全部这条仿射直线落在同一末格 $tL_0$。对 BA，B 先给 $\langle e_1,te_2\rangle$，A 后末格多项式就是 $h=c$，参数不丢。取 AB 的 $c=0$ 和 BA 的 $c=0$，末格相同，但第一级分别为 $\langle te_1,e_2\rangle$ 与 $\langle e_1,te_2\rangle$，确为不同格链。在 $h=0$ 纤维是一维；任意 $h\ne0$ 时，AB 不可能而 BA 唯一，故纤维维数为零。维数本来就不恒定；式 (44.1) 是从固定字词的两条仿射直线及其闭过滤得到的。

</div>

## 第四十五章　分圆域中的 Frobenius 为什么就是素数的剩余类

<div data-mb-solution="ch45-ex01-answer" data-mb-for="ch45-ex01">

$6$ 的因子是 $1,2,3,6$，前三个分圆多项式分别为 $X-1,X+1,X^2+X+1$。由分解恒等式，
$$
\Phi_6(X)=\frac{X^6-1}{(X-1)(X+1)(X^2+X+1)}
=\frac{X^3+1}{X+1}=X^2-X+1.
$$
取 $\zeta_6=e^{2\pi\mathrm i/6}$、$\zeta_3=e^{2\pi\mathrm i/3}$，有 $\zeta_3=\zeta_6^2$ 且 $\zeta_6=1+\zeta_3$（可直接由复数值核对），故生成的两个域相同。次数核对为 $\varphi(6)=2=\varphi(3)$，与不可约多项式次数一致。

</div>

<div data-mb-solution="ch45-ex02-answer" data-mb-for="ch45-ex02">

模八的单位为 $1,3,5,7$，后三者平方均为一，且自身不为一，所以阶为二；$17\bmod8=1$，阶一。因为 $\varphi(8)=4$，对 $p=3,5,7$，分圆多项式各分成两个互异的二次不可约因子，实际素理想数为两个，其各自剩余域分别具有 $3^2=9$、$5^2=25$、$7^2=49$ 个元素。对 $p=17$，则有四个一次因子，四个素理想各自的剩余域为 $\mathbb F_{17}$。这些素数都不整除八，因此不分歧，可以直接使用定理 45.4。

</div>

<div data-mb-solution="ch45-ex03-answer" data-mb-for="ch45-ex03">

在模十一中，$3^2=9$、$3^3=27\equiv5$、$3^4=15\equiv4$、$3^5=12\equiv1$。因五为素数且 $3\ne1$，三的阶正好为五。其四个非平凡幂均为五阶元素，因而是 $\overline\Phi_5$ 的四个根：
$$
\overline\Phi_5(X)=(X-3)(X-9)(X-5)(X-4)\ \text{于 }\mathbb F_{11}[X].
$$
各根互异且乘积两边首一、同次数，故无需再展开即可核对。因 $11\equiv1\bmod5$，定理 45.3 预计四个一次因子，与实际一致。

</div>

<div data-mb-solution="ch45-ex04-answer" data-mb-for="ch45-ex04">

模五的二的幂依次为 $1,2,4,3$。所以 $\chi(1)=1,\chi(2)=\mathrm i,\chi(4)=-1,\chi(3)=-\mathrm i$。对所列素数，其模五剩余类为 $2,3,1,4$，故相应的局部因子依次为
$$
(1-\mathrm i\,2^{-s})^{-1},\quad
(1+\mathrm i\,3^{-s})^{-1},\quad
(1-11^{-s})^{-1},\quad
(1+19^{-s})^{-1}.
$$
从分圆 Galois 角色侧看，同样的列表来自各自算术 Frobenius $\sigma_p$ 的一维特征值。注意第三个和第四个分别取角色值一与负一，不必把所有有限角色值都当作正数。

</div>

<div data-mb-solution="ch45-ex05-answer" data-mb-for="ch45-ex05">

未分歧素数的剩余域次数均为 $f_p$，上方素理想数为 $\varphi(N)/f_p$。完全分裂表示有 $\varphi(N)$ 个上方素理想且各自次数一，这等价于 $f_p=1$，也就是单位群中 $p$ 的剩余类为一。只产生一个素理想则当且仅当 $f_p=\varphi(N)$，亦即该剩余类具有整个单位群的阶，生成该群。模八的单位群有四个元素且每个元素平方都为一，故没有阶四的元素。所以虽然存在完全分裂的未分歧素数，但不可能有只产生一个上方素理想的未分歧素数。

</div>

## 第四十六章　Dirichlet 角色在 Fourier 变换下，怎样恢复同一个 L 函数

<div data-mb-solution="ch46-ex01-answer" data-mb-for="ch46-ex01">

模四的真因子只有一、二，它们的单位群都平凡。角色在单位剩余类一、三上取不同值，所以不经这些群分解，确为本原。$\chi(-1)=\chi(3)=-1$，故 $\epsilon=1$。Gauss 和直接为
$$
\tau(\chi)=e^{2\pi\mathrm i/4}-e^{6\pi\mathrm i/4}=2\mathrm i,
\qquad W(\chi)=2\mathrm i/(\mathrm i\sqrt4)=1.
$$
因角色为实，$\bar\chi=\chi$；完备函数为 $(4/\pi)^{(s+1)/2}\Gamma((s+1)/2)L(s,\chi)$，并满足 $\Lambda(s,\chi)=\Lambda(1-s,\chi)$。该计算没有涉及非本原模数的删因子问题。

</div>

<div data-mb-solution="ch46-ex02-answer" data-mb-for="ch46-ex02">

在模六的单位群中，一和五分别约化为模三的一和二，而模三非平凡角色在它们上取一和负一，因此给定角色恰经模三约化分解，不本原。计算
$$
\tau(\chi)=e^{\pi\mathrm i/3}-e^{5\pi\mathrm i/3}=\mathrm i\sqrt3,
$$
$$
\tau_2(\chi)=e^{2\pi\mathrm i/3}-e^{10\pi\mathrm i/3}
=\mathrm i\sqrt3.
$$
这里 $\chi(2)=0$，却有 $\tau_2(\chi)\ne0$；同时 $|\tau(\chi)|=\sqrt3\ne\sqrt6$。所以本原定理中的两个结论对这一非本原角色均不成立。单位频率换元关系仍有效，但本原性保证的非单位频率消失已经失效。

</div>

<div data-mb-solution="ch46-ex03-answer" data-mb-for="ch46-ex03">

令 $a=t/N>0$，$f(x)=e^{-\pi a x^2}$。普通高斯变换为 $\widehat f(\xi)=a^{-1/2}e^{-\pi\xi^2/a}$。对 $\xi$ 求导，一方面
$$
\frac{d}{d\xi}\widehat f(\xi)
=-2\pi\mathrm i\,\widehat{xf}(\xi),
$$
另一方面等于 $-2\pi\xi a^{-3/2}e^{-\pi\xi^2/a}$。比较并将两边除以 $-2\pi\mathrm i$，得到
$$
\widehat{xf}(\xi)
=\mathrm i^{-1} a^{-3/2}\xi e^{-\pi\xi^2/a}
=(-\mathrm i)(N/t)^{3/2}\xi e^{-\pi N\xi^2/t}.
$$
指数 $3/2=1/2+\epsilon$，相位 $\mathrm i^{-1}=-\mathrm i$，正合（46.3）的奇情形。

</div>

<div data-mb-solution="ch46-ex04-answer" data-mb-for="ch46-ex04">

这里 $\epsilon=1,W=1$ 且 $\bar\chi_3=\chi_3$。从全平面的积分表示（46.7）对 $s$ 求导，在 $s=1/2$ 得
$$
\Lambda'(1/2,\chi_3)=\frac14\int_0^\infty
\theta_{\chi_3}(t)t^{-1/4}\log t\,dt.
$$
使用 theta 关系 $\theta_{\chi_3}(t)=t^{-3/2}\theta_{\chi_3}(1/t)$，令 $u=1/t$。$t^{-3/2-1/4}$ 与 $dt=-u^{-2}du$ 合成 $u^{-1/4}$，而 $\log t=-\log u$。调整积分上下端后，右侧恰成为原积分的负值，所以其值为零。指数衰减保证所有微分和换元合法。这个推导不需要 $\Lambda(1/2,\chi_3)$ 非零；它只说明函数在对称中心的一阶导数消失，中心值是否为零是另一问题。

</div>

<div data-mb-solution="ch46-ex05-answer" data-mb-for="ch46-ex05">

奇角色的 theta 变换为 $\theta_\chi(t)=W(\chi)t^{-3/2}\theta_{\bar\chi}(1/t)$。在 $\Lambda(s,\chi)$ 的 Mellin 积分中，原指数为 $(s+1)/2-1$，乘 $t^{-3/2}$ 后变为 $(s-4)/2$。令 $u=1/t$，$dt=-u^{-2}du$，合起来指数为 $-(s-4)/2-2=-s/2$，恰等于新参数 $1-s$ 的 $(1-s+1)/2-1$。因此积分匹配 $\Lambda(1-s,\bar\chi)$。

具体地，奇角色的被积 theta 项含一个 $m$ 因子，Gamma 积分把它与 $m^{-(s+1)}$ 合起来才得到 $m^{-s}$，由此 Gamma 参数应为 $(s+1)/2$。若改用 $s/2$，直接将 Mellin 幂换成相应值，则得到的是 $m^{1-s}$ 的级数项，而不是原来的 $m^{-s}$；若只把完备函数的 Gamma 因子替换，函数方程两侧会额外带上两种 Gamma 比值，不能原封不动维持（46.6）的相位公式。

</div>

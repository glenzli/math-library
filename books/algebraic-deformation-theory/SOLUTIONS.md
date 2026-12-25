# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解答。** 由式（1.1），$1$ 仍是单位元。按命题 1.3 证明中的三线性论证，只要检验基三元组。不含 $1$ 的只有 $(t,t,t)$，而
$$
\begin{aligned}
(t*_\mu t)*_\mu t
  &=\varepsilon(u\,1+vt)*_\mu t=\varepsilon u t,\\
t*_\mu(t*_\mu t)
  &=t*_\mu\varepsilon(u\,1+vt)=\varepsilon u t.
\end{aligned}
$$
外面已有因子 $\varepsilon$，所以两式中只需用原乘法算 $u\,1+vt$ 与 $t$ 的乘积。含 $1$ 的基三元组上，结合律由单位元的性质得到。因此任意 $u,v$ 都给出结合乘法。

记 $(u',v')$ 对应的扰动为 $\nu$。若有从 $*_\mu$ 到 $*_\nu$ 的坐标变换 $F_f$，写 $f(t)=\alpha\,1+\beta t$，则命题 1.5 在 $(t,t)$ 上给出
$$
(u-u')\,1+(v-v')t=2\alpha t.
$$
比较常数分量，必有 $u=u'$。反过来，若 $u=u'$，取
$$
f(1)=0,\qquad f(t)=\frac{v-v'}{2}\,1.
$$
在含 $1$ 的基向量对上，式（1.4）两边都是零；在 $(t,t)$ 上，两边都是 $(v-v')t$。由实双线性，式（1.4）对所有输入成立。故 $F_f$ 是所求的变换，且 $F_f(1)=1$。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解答。** 要把 $*_\mu$ 送到 $*_0$，在命题 1.5 中取 $\nu=0$。对 $f(a)=Xa$，式（1.4）的右边为
$$
a(Xb)-X(ab)+(Xa)b=aXb.
$$
对 $f(a)=aX$，右边为
$$
a(bX)-(ab)X+(aX)b=aXb.
$$
这里的抵消只用了矩阵乘法结合，没有交换任何因子的次序。两个 $F_f$ 都是保持乘法的双射。将 $*_\mu$ 的两种三重乘积都送到 $*_0$，得到的结果因 $*_0$ 结合而相等；再用双射的单射性，就得到 $*_\mu$ 结合。

由式（1.3），两个映射相同当且仅当 $Xa=aX$ 对所有 $a\in M_2(\mathbb R)$ 成立。写
$$
X=\begin{pmatrix}p&q\\r&u\end{pmatrix},
$$
并记 $E_{ij}$ 为仅在第 $i$ 行第 $j$ 列有一个 $1$ 的矩阵。令 $a=E_{11}$，比较 $XE_{11}$ 与 $E_{11}X$ 的非对角分量，得到 $q=r=0$。再令 $a=E_{12}$，此时 $XE_{12}=pE_{12}$、$E_{12}X=uE_{12}$，所以 $p=u$。反过来，若 $X=pI$，则 $Xa=pa=aX$ 对所有 $a$ 成立。因此两个映射恰在 $X$ 为标量矩阵时相同。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解答。** 设 $d=\mu(1,1)$。由于 $*_\mu$ 结合，命题 1.3 的式（1.2）成立。在 $(1,1,a)$ 上，该式给出
$$
da+\mu(1,a)=\mu(1,a)+\mu(1,a),
$$
所以 $\mu(1,a)=da$。在 $(a,1,1)$ 上，该式给出 $2\mu(a,1)=ad+\mu(a,1)$，所以 $\mu(a,1)=ad$。

因此 $e=1-\varepsilon d$ 是新乘法的单位元。事实上，对任意常量 $a$，式（1.1）给出
$$
e*_\mu a=a+\varepsilon\bigl(\mu(1,a)-da\bigr)=a,\qquad
a*_\mu e=a+\varepsilon\bigl(\mu(a,1)-ad\bigr)=a.
$$
由 $D$ 双线性，这两个等式推广到 $A_D$ 的所有元素。单位元唯一，因为若另有单位元 $e'$，则 $e*_\mu e'$ 一方面等于 $e$，另一方面等于 $e'$。

取实线性映射 $f(a)=da$，于是 $f(1)=d$，按式（1.3）有 $F_f(e)=1$。定义
$$
\nu(a,b)=\mu(a,b)-a f(b)+f(ab)-f(a)b.
$$
命题 1.5 表明 $F_f$ 把 $*_\mu$ 的乘积送到 $*_\nu$ 的乘积。由于 $F_f$ 是双射，任取 $*_\nu$ 的三个输入，都可取其原像，在 $*_\mu$ 中用结合律再施以 $F_f$，所以 $*_\nu$ 结合。同样，对任意 $z=F_f(w)$，有 $1*_\nu z=F_f(e*_\mu w)=z$，也有 $z*_\nu 1=z$。因此 $*_\nu$ 是以原来的 $1$ 为单位元的等价形变。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解答。** 原乘法为 $e^2=e$、$g^2=g$、$eg=ge=0$。代入题中的 $\mu$，得到
$$
\mu(e,e)=-g,\qquad \mu(e,g)=\mu(g,e)=g,\qquad \mu(g,g)=0.
$$
按命题 1.5，$F_f$ 把双数上的 $*_\mu$ 送到 $*_0$，所以 $*_\mu$ 结合。

在 $D_2$ 上用 $m+s\mu$ 定义乘法 $\star$，则 $e\star e=e-sg$、$e\star g=sg$、$g\star g=g$。因此
$$
(e\star e)\star g=sg-sg=0,\qquad
e\star(e\star g)=s^2g.
$$
按定义 1.7 的系数表示，$s^2g\ne 0$，所以这张表不结合。

对每个 $N\ge1$，把 $f$ 按 $D_N$ 线性扩张到 $A_{D_N}$。由于 $f^2=0$，$F_N=\operatorname{id}+s f$ 与 $G_N=\operatorname{id}-s f$ 互为逆映射。用 $\cdot$ 表示原乘法的 $D_N$ 双线性扩张，定义
$$
u\diamond_N v=G_N\bigl(F_N(u)\cdot F_N(v)\bigr).
$$
这给出 $D_N$ 双线性乘法。将两种括号所得的 $\diamond_N$ 乘积施以 $F_N$，就得到原乘法的两种括号。原乘法按分量相乘，扩张后仍结合，因此 $\diamond_N$ 也结合。由 $F_N(e)=e+sg$、$F_N(g)=g$ 算得
$$
e\diamond_N e=e-sg+s^2g,\qquad
e\diamond_N g=g\diamond_N e=sg,\qquad
g\diamond_N g=g.
$$
与 $m+s\mu$ 相比，只有 $(e,e)$ 这一格添了 $s^2g$。模 $s^2$ 后恢复给定的一阶形变；对任何 $1\le M\le N$，模 $s^{M+1}$ 后也得到同一公式在 $D_M$ 上给出的表，故各阶延伸相容。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解答。** 原乘法为零，所以式（1.2）里的 $\mu(a,b)c$ 和 $a\mu(b,c)$ 为零；又因 $ab=bc=0$，另两项也由双线性为零。命题 1.3 因而说明每个 $*_\mu$ 都结合。在式（1.4）中，零乘法使右边恒为零，其中 $f(ab)=f(0)=0$。所以 $*_\mu$ 和 $*_\nu$ 等价必有 $\mu=\nu$；若 $\mu=\nu$，恒等映射就给出等价。

若有二阶延伸 $\star$，按定义 1.7，它在常量上必形如 $a\star b=s\mu(a,b)+s^2\nu(a,b)$。由于没有常量乘积，外层乘法至少再带来一个 $s$，所以内层的二次修正项在三重乘积里被 $s^3=0$ 消去。对任意 $a,b,c\in V$，
$$
(a\star b)\star c=s^2\mu(\mu(a,b),c),\qquad
a\star(b\star c)=s^2\mu(a,\mu(b,c)).
$$
比较二次分量，得到 $\mu(\mu(a,b),c)=\mu(a,\mu(b,c))$，即 $\mu$ 本身结合。

反过来，若 $\mu$ 结合，对每个 $N\ge1$，在常量上令 $a\diamond_N b=s\mu(a,b)$，再按 $D_N$ 双线性展开。常量三元组的两种括号所得乘积分别为 $s^2\mu(\mu(a,b),c)$ 和 $s^2\mu(a,\mu(b,c))$，因假设而相等。由命题 1.3 证明所用的三线性论证，$\diamond_N$ 在整个 $V_{D_N}$ 上结合。这些乘法模 $s^2$ 都给出原来的一阶形变，且截断只改变系数环，不改变常量乘积的公式，所以延伸相容。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 的解答。** $A$ 交换，故 $HH^0(A,A)=A$，且所有内导子为零。若 $D$ 为导子，从 $D(1)=D(1\cdot1)=2D(1)$ 得 $D(1)=0$。令 $v=D(x)$。导子律逐次给出 $D(x^2)=2xv$、$D(x^3)=3x^2v$，因此 $3x^2v=0$ 是必要条件。反过来，给定满足该条件的 $v$，定义 $k[x]\to A$ 的映射 $g\mapsto g'(x)v$（右边取剩余类）。多项式求导的乘积法则给出导子律。如果 $g=x^3h$，其导数乘 $v$ 的剩余类为 $3x^2h(x)v+x^3 h'(x)v=0$，所以此映射能下传到 $A$，且送 $x$ 到 $v$。基 $1,x,x^2$ 上的值已由 $v$ 决定，故无其他导子。

写 $v=v_0+v_1x+v_2x^2$。若特征不为三，$3x^2v=0$ 等价于 $v_0=0$，所以 $HH^1$ 通过取 $D(x)$ 同构于 $kx\oplus kx^2$。若特征为三，$v$ 任意，$HH^1$ 因而通过同一对应同构于整个 $A$。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 的解答。** 一份规范化二上链由在 $W\times W$ 上的值决定。写 $\mu(a,b)=\phi(a,b)1+\psi(a,b)$，其中 $\phi$ 取值于 $k$、$\psi$ 取值于 $W$。对 $a,b,c\in W$，由 $W^2=0$ 得
$$
(\delta\mu)(a,b,c)=\phi(b,c)a-\phi(a,b)c .
$$
若 $\delta\mu=0$，固定任意非零 $a$ 和任意 $b$，选一个与 $a$ 线性无关的 $c$。上式为零，独立性迫使 $\phi(a,b)=0$。对 $a=0$ 时结论也由双线性成立，因此 $\phi=0$。反过来，所有取值在 $W$ 中的 $\psi$ 使这个式子为零；因为 $\delta\mu$ 规范化，输入含 $1$ 的情况也自动为零。于是二余循环空间正是 $\operatorname{Hom}_k(W^{\otimes2},W)$。

一个规范化一上链在 $W$ 上写成 $f(a)=\lambda(a)1+\rho(a)$，其中 $\lambda$ 取标量、$\rho$ 取值于 $W$。在 $a,b\in W$ 上有
$$
(\delta f)(a,b)=\lambda(b)a+\lambda(a)b.
$$
任意 $\lambda$ 都能由某个这样的 $f$ 实现。映射 $\lambda\mapsto\delta f$ 是单射：若 $\lambda\ne0$，取 $b$ 使 $\lambda(b)\ne0$，再取非零 $a\in\ker\lambda$，因为 $d\ge2$ 可做到，此时 $\delta f(a,b)=\lambda(b)a\ne0$。故二边界维数是 $d$，二余循环维数是 $d^3$，二次上同调的维数为 $d^3-d$。论证未除以任何整数，特征二也适用。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 的解答。** 设 $e_i$ 是第 $i$ 个坐标为 $1$、其余为零的向量。取张量 $\sum_i e_i\otimes e_i$。由 $e_i^2=e_i$，其乘积和为 $\sum_i e_i=1$。对任意 $a=(a_1,\ldots,a_r)$，有
$$
\sum_i a e_i\otimes e_i
=\sum_i a_i e_i\otimes e_i
=\sum_i e_i\otimes e_i a .
$$
这核对了命题 2.5 的两个条件。于是给定规范化二余循环 $\mu$，取 $f(a)=\sum_i e_i\mu(e_i,a)$，即命题中 $h\mu$ 的公式。由于 $\mu(e_i,1)=0$，$f(1)=0$；又由 $\delta h+h\delta=\operatorname{id}$ 及 $\delta\mu=0$ 得 $\delta f=\mu$。所以 $\operatorname{id}+\varepsilon f$ 从给定形变送到原乘法。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 的解答。** 规范化 $n$ 上链 $f$（$n\ge1$）完全由 $f(x,\ldots,x)=u+vx$ 决定，因为 $1,x$ 是基，任何含 $1$ 的取值都规定为零。内部合并项在全为 $x$ 的输入上含 $x^2=0$，只剩
$$
(\delta f)(x,\ldots,x)=x(u+v x)+(-1)^{n+1}(u+v x)x
=\bigl(1+(-1)^{n+1}\bigr)u x.
$$
从零次到一次的微分为零，因为 $A$ 交换。若特征为二，则所有微分都是零，对每个 $n\ge1$，$HH^n_{\mathrm{nor}}$ 都通过这组取值同构于 $A$。若特征不为二，正奇数次的微分把 $u+v x$ 送到 $2u x$，正偶数次的微分为零。故对正奇数 $n$，余循环的取值构成 $kx$，而边界为零；对正偶数 $n$，余循环取值任意，边界是 $kx$。于是分别得到一维空间 $kx$ 与 $A/kx$。这里的空间同构用的是规范化复形，不需要扩大到所有非规范化上链。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 的解答。** 标量环中 $E^2=0$。常量上的乘法唯一写成 $ab+\mu(a,b)$，其中 $\mu(a,b)\in A\otimes E$，再用标量双线性延拓。固定单位恰要求 $\mu$ 规范化。计算结合子时，两份修正相乘带两个 $E$ 系数而为零；留下的一份修正给出 $(\delta\otimes\operatorname{id}_E)\mu=0$。同构在常量上写成 $a\mapsto a+f(a)$，其中 $f(a)\in A\otimes E$，且 $f(1)=0$。它的修正在线性延拓后平方为零，所以以负修正为逆。和第二章的一次系数比较相同，两个乘法等价恰当且仅当其修正之差为 $(\delta\otimes\operatorname{id}_E)f$。

为了用上 $HH^2_{\mathrm{nor}}(A,A)$，可对各次数使用自然映射
$$
C^n_{\mathrm{nor}}(A)\otimes E\longrightarrow
\operatorname{Hom}_k(A^{\otimes n},A\otimes E)_{\mathrm{nor}},
\qquad f\otimes e\longmapsto \bigl(\mathbf a\mapsto f(\mathbf a)\otimes e\bigr).
$$
它是同构：取 $E$ 的有限基后，每个右侧映射可按这一组基唯一取出有限多个 $A$ 值分量，规范化条件逐分量成立。自然映射的定义不依赖基。微分也逐分量计算，所以余循环与边界之商是 $HH^2_{\mathrm{nor}}(A,A)\otimes E$。换一组基只改变坐标，不改变上述自然映射。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 的解答。** 令 $\mu_1=0,\mu_2=\mu,\mu_3=0$。对来自 $W=kx\oplus ky$ 的三个输入，$\delta\mu$ 的四项均为零，因为 $W^2=0$ 且 $\mu$ 取值在 $W$ 中；若有单位输入，$\delta\mu$ 规范化也给零。所以二次系数满足结合条件，三次条件也是零：可能的两份正次数修正只能是 $\mu_1,\mu_2$ 的组合，而 $\mu_1=0$。故三阶结合。

到了四次，正次数的组合只有 $(1,3),(2,2),(3,1)$，前后两种都有零因子。因此 $Q_4(x,x,x)=\mu(\mu(x,x),x)-\mu(x,\mu(x,x))=y$。对任意二上链 $\nu$，由于 $x^2=0$ 与原乘法交换，$(\delta\nu)(x,x,x)=x\nu(x,x)-\nu(x,x)x=0$，所以 $Q_4$ 不是边界，不能降下这个误差。更换三次系数只可能改变含 $\mu_1$ 的项，一律为零，故不改变这一结论。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 的解答。** 一个二阶延伸固定单位，全部还未给定的表项只有 $x\star x$ 的二次部分。因此它必须且可以写成
$$
x\star x=s(\alpha+\beta x)+s^2(u+vx),\qquad u,v\in k.
$$
在含有 $1$ 的基三元组中，结合性直接成立。对 $(x,x,x)$，写 $x\star x=\lambda+\gamma x$，其中 $\lambda,\gamma\in D_2$；则 $(x\star x)\star x=\lambda x+\gamma(x\star x)=x\star(x\star x)$。由三线性知任意 $u,v$ 都给延伸。

若同构固定单位且模 $s^2$ 为恒等，则可写成 $\operatorname{id}+s^2 f$，其中 $f(1)=0$。令 $f(x)=b+c x$。在旧乘法里 $x^2=0$，故 $(\delta f)(x,x)=2b x$。由命题 3.4，两个次系数的差必须而且只须等于这种变化。若特征不为二，$u$ 必相同，但可取 $b=(v-v')/2$ 任意改动 $v$。若特征为二，变化全为零，两个坐标都必须相同。于是两种场合，类分别由 $u$ 或 $(u,v)$ 参数化。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 的解答。** 在 $D_2$ 上有 $F^{-1}=\operatorname{id}-sf+s^2f^2$，其中 $f^2=f\circ f$。因为
$$
F(a)F(b)=ab+s(f(a)b+af(b))+s^2 f(a)f(b),
$$
代入 $F^{-1}$ 后得到
$$
\begin{aligned}
\mu(a,b)&=f(a)b+af(b)-f(ab)=(\delta f)(a,b),\\
\nu(a,b)&=f(a)f(b)-f(f(a)b+af(b))+f^2(ab).
\end{aligned}
$$
$F$ 固定 $1$，故新表保持旧单位；且由定义 $F$ 是到旧乘法的线性代数同构，因此新表结合。命题 3.1 说明 $\delta\nu=Q_2(\delta f)$。这就把 $Q_2$ 写成一个具体的规范化二上链的微分，而不是只断言它的类为零。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 的解答。** 在矩阵代数上，第二章例题 2.6 使用的 $h$ 是
$$
(h f)(a_1,\ldots,a_{n-1})=\sum_{j=1}^d E_{j1} f(E_{1j},a_1,\ldots,a_{n-1}).
$$
已知 $Q_{N+1}$ 是三余循环，且 $h$ 保持规范化，所以可以直接取
$$
\nu(a,b)=(h Q_{N+1})(a,b)=\sum_{j=1}^d E_{j1}Q_{N+1}(E_{1j},a,b).
$$
由 $\delta h+h\delta=\operatorname{id}$ 得 $\delta\nu=Q_{N+1}$，故确是延伸。若 $\nu,\nu'$ 是两个延伸次系数，$\xi=\nu-\nu'$ 是规范化二余循环。取
$$
f(a)=(h\xi)(a)=\sum_{j=1}^d E_{j1}\xi(E_{1j},a).
$$
同理 $\delta f=\xi$，且 $f(1)=0$。因此 $F=\operatorname{id}+s^{N+1}f$ 从 $\nu$ 的表送到 $\nu'$ 的表，固定单位，模 $s^{N+1}$ 也确为恒等。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 的解答。** 两张表的一次系数相同，二次系数在 $(x,x)$ 上的差为标量 $c-d$。若一个同构模 $s^2$ 是恒等，必有形如 $\operatorname{id}+s^2 f$，在 $(x,x)$ 上需要
$$
(c-d)1=(\delta f)(x,x)=2 b x
$$
其中 $b$ 是 $f(x)$ 的常数分量。这在 $c\ne d$ 时不可能，因为 $1,x$ 无关。

令 $u=(c-d)/2$，取 $D_2$-线性映射 $F(1)=1$、$F(x)=(1+us)x$。$1+us$ 在截断环上可逆，故 $F$ 是双射，模 $s$ 为恒等。核对唯一可能不同的基向量积：
$$
F(x\star x)=s+c s^2,\qquad
F(x)\star' F(x)=(1+us)^2(s+d s^2)=s+(d+2u)s^2=s+c s^2 .
$$
在含 $1$ 的其他基对上，$F$ 固定单位便足够，因此是同构。模 $s^2$ 后，它仍保持单位，而且 $(1+us)^2s=s$；故它是给定的一阶表的自同构，虽不必是恒等。这说明若允许非平凡的低阶自同构，可能识别原本属于不同挠子点的二阶延伸。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 题解。** $f$ 为一元时，$|f|=0$，所以把它放进 $\mu_0$ 的两个槽位都取正号，而 $f$ 只有一个位置来接收 $\mu_0$。因此
$$
[\mu_0,f](a,b)=f(a)b+a f(b)-f(ab)=(\delta f)(a,b).
$$
$g$ 为二元时，$|g|=|\mu_0|=1$。每个插入和式的后一项改取负号，而构成括号时又要减去带符号 $-1$ 的逆序插入，因此两个插入相加：
$$
[\mu_0,g](a,b,c)=g(a,b)c-a g(b,c)+g(ab,c)-g(a,bc)
=-(\delta g)(a,b,c).
$$
一元与二元的差别来自 $(-1)^{|g|}$ 这类平移次数的符号，不是把 $\delta$ 改为另一种符号约定。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 题解。** 由 $g(x,x)=0$，可知
$$
(f\circ g)(x,x,x)=f(0,x)-f(x,0)=0.
$$
而 $f(x,x)=x^2$，所以
$$
(g\circ f)(x,x,x)=g(x^2,x)-g(x,x^2)=1.
$$
两个函数的平移次数都是 $1$，括号在这里是两个插入相加，故 $[f,g](x,x,x)=1$。在 $(1,x,x)$ 上，四个候选项是
$$
f(g(1,x),x),\quad f(1,g(x,x)),\quad
g(f(1,x),x),\quad g(1,f(x,x)).
$$
前一、三项因内层函数在输入 $1$ 时为零，第二、四项因外层函数直接收到 $1$，所以四项全零，$[f,g](1,x,x)=0$。把 $1$ 放到其他任一槽位，也只能落到内层或外层，所以同样消失。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 题解。** 两个函数都是一元，插入就是普通复合，且次数都是零。所以 $[f,g]=fg-gf$。从
$$
f(x)=0,\quad f(y)=x,\qquad g(x)=y,\quad g(y)=0
$$
得到 $[f,g](x)=x$、$[f,g](y)=-y$。两个导子的交换子仍是导子：对 $ab$ 两次用 Leibniz 公式，$fg(ab)$ 与 $gf(ab)$ 的两个混合项 $g(a)f(b),f(a)g(b)$ 相同，在作差时取消，只留 $[f,g](a)b+a[f,g](b)$。导子在 $k[x,y]$ 上由 $x,y$ 的值确定，因为对每个单项式可以反复应用乘积公式；因此
$$
[f,g]=x\partial_x-y\partial_y.
$$
它是导子，故 Hochschild 一次微分为零。由 $d$ 与 $\delta$ 在一元上链上相同，得 $d[f,g]=0$。也可用命题 4.4 的微分规则，从 $df=dg=0$ 得到同一结论。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 题解。** 在 $s^4=0$ 下，$d\varphi=s df+s^2 dg+s^3 dh$，而
$$
\varphi\circ\varphi=s^2(f\circ f)+s^3(f\circ g+g\circ f).
$$
插入 $h$ 至少再乘一个 $s$，所以不会进入这次截断。按定理 4.5 比较三个系数，结合恰要求
$$
df=0,\qquad dg+f\circ f=0,\qquad dh+f\circ g+g\circ f=0.
$$
三者均为二元上链，故 $d=-\delta$，也可写成
$$
\delta f=0,\qquad \delta g=f\circ f,\qquad
\delta h=f\circ g+g\circ f.
$$
第一次混合项在三阶，是一次函数与二次函数的两种插入；二阶项只有一次函数与自身的插入。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 题解。** 含 $1$ 的基三元组上，$f\circ f$ 因为两层均规范化而为零。其余输入只用 $x,x^2$。若内层 $f$ 取值为 $0$ 或 $1$，外层分别因线性性或规范化而为零。内层唯一可能产生非零且非标量值的基对是 $(x^2,x^2)$，输出是 $x$；此时外面的另一个输入必须是 $x^2$ 才有非零输出。故只有 $(x^2,x^2,x^2)$ 可能留下项，而在这一组两种插入都等于 $1$，相减为零。因此 $f\circ f=0$。

若特征为二，任意二元上链 $b$ 都满足 $[b,b]=2b\circ b=0$，这并不约束 $b\circ b$。例如第三章中取 $A=k1\oplus kx\oplus ky$、$x,y$ 的积均为零，并令 $b(x,x)=b(y,x)=y$、其他基对取零，则
$$
(b\circ b)(x,x,x)=b(y,x)-b(x,y)=y\ne0.
$$
即使在特征二，这个值也不为零。所以需要直接检验结合子，而不能先将它乘以 $2$ 再判断消失。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 题解。** 两个映射的源环都是 $R'=k[s]/(s^4)$，极大理想为 $(s)$。第一个的核是 $(s^3)$，与 $(s)$ 的乘积为 $(s^4)=0$，故为小扩张；核的平方当然也为零。第二个的核是 $(s^2)$，其平方依旧为 $(s^4)=0$，但 $s\cdot s^2=s^3\ne0$，所以不是小扩张。

在第二种情况下，两次取核值的项仍会消去，因为核平方为零；但是一个核值修正与原试验乘法的正阶项混合，可能给出 $s$ 乘 $s^2$ 这种非零的 $s^3$ 项。因此不能把 $\widetilde m\circ\nu+\nu\circ\widetilde m$ 中的 $\widetilde m$ 自动替换为原乘法，定理 5.2 的线性化步骤缺了 $\mathfrak m'J=0$。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 题解。** 先任选一个保持单位的试验表 $\widetilde m$。令 $Q$ 为它的结合子，定理 5.2 给出 $\delta Q=0$。把命题 2.5 的收缩记为 $H$，对 $J$ 系数逐项作用；即若写 $Q=\sum_\ell Q_\ell\otimes j_\ell$，取 $H Q=\sum_\ell(H Q_\ell)\otimes j_\ell$。由 $\delta H+H\delta=\operatorname{id}$，
$$
\delta(HQ)=Q-H(\delta Q)=Q.
$$
故 $\widetilde m+H Q$ 就是一个延伸。

任取两个延伸，写作 $\widetilde m+\nu$ 与 $\widetilde m+\nu'$，相减给二余循环 $\nu-\nu'$。同一收缩给
$$
h=H(\nu-\nu'),\qquad \delta h=\nu-\nu'.
$$
$h$ 规范化且取值带 $J$，故 $F=\operatorname{id}+h$ 固定单位、模 $J$ 为恒等，逆为 $\operatorname{id}-h$。由命题 5.3 的方向约定，$F$ 把第一张延伸表送到第二张。这些公式不用除以矩阵代数的大小。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 题解。** 在 $R'=k[s,t]/(s^2,t^2)$ 中，$1,s,t,st$ 是一组底域基，自然投影到 $R$ 的核恰为 $J=k\cdot st$。极大理想由 $s,t$ 生成，而 $s(st)=s^2t=0,\ t(st)=st^2=0$，故这是小扩张。

沿用试验表 $\mu_0+s f+t g$，其结合子在新底环内只剩
$$
Q=st(f\circ g+g\circ f).
$$
在 $(x,x,x)$ 处，例题 5.4 的计算给出 $Q(x,x,x)=-y\otimes st\ne0$。然而对任何二元修正 $\nu$，按 $J=k\cdot st$ 的基写成 $u\otimes st$ 后，$(\delta\nu)(x,x,x)=0$，因为 $x^2=0$，且原代数中 $xu(x,x)=u(x,x)x$。因此 $\delta\nu=Q$ 无解，由定理 5.2 没有延伸。此时不只是纯平方的障碍类消失，而是底环根本没有 $s^2,t^2$ 这两个方向；混合方向仍保留。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 题解。** 映射 $R/\mathfrak m^{j+1}\to R/\mathfrak m^j$ 的核为 $\mathfrak m^j/\mathfrak m^{j+1}$。源环中极大理想为 $\mathfrak m/\mathfrak m^{j+1}$，它乘核会进入 $\mathfrak m^{j+1}$，故在源中为零。这正是小扩张条件。取 $L$ 使 $\mathfrak m^L=0$，当 $j\ge L$ 时对应商已为 $R$。

若 $HH^3_{\mathrm{nor}}=0$，每次向高一层延伸的障碍空间都是零。由定理 5.2 从已给的一层开始反复延伸，最多到第 $L$ 层便得到 $R$ 上的表。

若 $HH^2_{\mathrm{nor}}=0$，取一张给定的 $R$ 上乘法表，从 $R/\mathfrak m=k$ 的恒等识别起步。假设已有一个等价把该表在第 $j$ 层的还原送到原乘法：选一个含 $1$ 的基，在第 $j+1$ 层提升等价的线性系数并固定 $1$。所得线性图模极大理想为恒等，因此它与恒等的差把向量送进极大理想倍数；反复应用会进入更高幂，最终为零。所以有限几何和给出逆。这张提升将第 $j+1$ 层的给定表传到一个延伸，它与原乘法在第 $j$ 层相同。由命题 5.3、二上同调为零，这两个延伸还有一个模该小扩张核为恒等的等价。将两张等价复合，就延长了已取的识别。有限次得到 $R$ 上的等价，而且每一步都没有改变模 $\mathfrak m$ 为恒等的条件。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 题解。** 每个相对线性自同构都唯一写作 $\operatorname{id}+h$，其中 $h\in C^1_{\mathrm{nor}}(A)\otimes J$。在命题 5.3 中令两边为同一张表，保乘法条件恰为 $\delta h=0$，故 $h$ 必须是取 $J$ 系数的导子。又因 $J^2=0$，
$$
(\operatorname{id}+h_1)(\operatorname{id}+h_2)=\operatorname{id}+h_1+h_2.
$$
所以从 $h$ 到这个自同构的对应不仅是双射，而且保持加法和复合，给出所求群同构。这里不再取商掉内导子，故是 $Z^1_{\mathrm{nor}}$ 而不是 $HH^1_{\mathrm{nor}}$。

在 $A=k[x]/(x^2)$ 上，规范化后 $h$ 由 $h(x)=1\otimes a+x\otimes b$ 决定，其中 $a,b\in J$。导子律对唯一非平凡的基对 $(x,x)$ 要求
$$
0=h(x^2)=x h(x)+h(x)x=2x\otimes a.
$$
这也是充足条件，因为含单位的基对已由 $h(1)=0$ 满足导子律。若特征不为二，只能 $a=0$，而 $b$ 任意，自同构群是 $J$ 的加法群；若特征为二，$a,b$ 均任意，群是 $J\oplus J$ 的加法群。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 题解。** $u$ 和 $v$ 可交换：由 $v=u^2-\varepsilon u$，两者已都是 $u$ 的多项式。由结合律，
$$
u^3=u(v+\varepsilon u)
=\varepsilon(1+v)+\varepsilon u^2
=\varepsilon+2\varepsilon u^2 .
$$
因为 $1,u,u^2$ 也是基，唯一的首一关系是 $T^3-2\varepsilon T^2-\varepsilon=0$，其中公式也适用于 $\operatorname{char}k=2$。又
$$
v^2=(u^2-\varepsilon u)v
=u\cdot\varepsilon(1+v)-\varepsilon uv
=\varepsilon u.
$$
反过来在 $R[T]/(T^3-2\varepsilon T^2-\varepsilon)$ 中令 $u=T$、$v=T^2-\varepsilon T$。首一除法给出幂基，而 $1,u,v$ 只差一次初等换基，也是基。第一式按定义成立；第二式有
$$
uv=T^3-\varepsilon T^2
=\varepsilon+\varepsilon T^2
=\varepsilon(1+v).
$$
还原后 $u,v$ 是 $x,x^2$，这确实构造了要求的形变，没有额外的结合律条件。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 题解。** 设目标系数为 $(\alpha',\beta',\gamma')$，将源的变量送到目标中的 $U+\varepsilon h(U)$。计算余式给出
$$
\alpha'=\alpha,\qquad \beta'=\beta,\qquad \gamma'=\gamma+3h(0).
$$
若 $\operatorname{char}k=3$，只有同一三元组才同构；否则只须 $\alpha,\beta$ 分别相同，因为可解出所需常数项 $h(0)$。比较一个形变与自身时，$3h(0)=0$，而 $h$ 的一次、二次系数任意。复合时二次修正被 $\varepsilon^2=0$ 消去，因此带标记自同构群分别是 $k^{\oplus3}$ 与 $k^{\oplus2}$ 的加法群。特征非三时，两个自由坐标是 $h$ 的一次、二次系数，不含常数项。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 题解。** 按定理 6.4，$d=0$ 自成一类。若 $d$ 的首个非零项为 $\alpha s^j$，写 $d=\alpha s^j(1+p)$，取 $p\in(s)$；乘上近于 $1$ 的单位 $(1+p)^{-1}$ 即可换成 $\alpha s^j$。这样的单位乘法不会改变非零最低次项，故其余类以 $j=1,2,3$ 和 $\alpha\in k^\times$ 唯一标记。

求自同构时，$\alpha(1+p)$ 为单位，故 $(u-1)d=0$ 等价于 $(u-1)s^j=0$。在基 $1,s,s^2,s^3$ 上，后式要求 $u-1\in(s^{4-j})$，因此群为 $1+(s^{4-j})$，使用环乘法。特别是 $j=1$ 时为 $1+(s^3)$，$j=2$ 时为 $1+(s^2)$，$j=3$ 时为 $1+(s)$。在 $d=0$ 时，乘积条件无约束，群也是 $1+(s)$。最后两个群相同不代表两类形变等价。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 题解。** 任一带标记同构须形如 $X\mapsto uY+w$，其中 $u=1+a s+b s^2$，$w=c s+e s^2$。设目标关系为 $Y^2=\alpha' s+\beta' s^2$。特征二时交叉项为零，由 $s^3=0$ 有
$$
(uY+w)^2=(1+a^2s^2)(\alpha' s+\beta's^2)+c^2s^2
=\alpha' s+(\beta'+c^2)s^2.
$$
所以恰在 $\alpha=\alpha'$ 且 $\beta-\beta'\in\{c^2:c\in k\}$ 时存在带标记同构。充分性可取 $u=1$，将满足差值等式的 $c$ 放进 $w$ 即可；由命题 6.2，这给出同构。平方值在特征二下构成 $k$ 的加法子群，所以也可把第二个系数写成这个子群的加法陪集。例如在 $k=\mathbb F_2(\tau)$ 中，$\tau$ 不是平方：一个非零分式的平方，其分子与分母在 $\tau=0$ 的零点次数之差一定是偶数，而 $\tau$ 的这个次数为 $1$。所以将 $\beta$ 改为 $\beta+\tau$ 确实会改变形变类。固定一条关系时 $c^2=0$，域的性质给 $c=0$；带标记自同构恰为 $X\mapsto(1+a s+b s^2)X+e s^2$，三个参数 $a,b,e$ 均可任取。这里消掉二次线性项的标量平移论证不能套用，因为 $2=0$。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 题解。** 直接求幂得到
$$
Y^3=X^3+3sX^4+3s^2X^5+s^3X^6=s+3s^2X=s+3s^2Y.
$$
用到了 $X^4=sX$、$X^5=sX^2$ 和 $s^3=0$。新元素 $Y$ 还原为 $x$，有幂基，所以这确为它的首一关系。旧关系 $T^3-s$ 和新关系 $T^3-3s^2T-s$ 都没有二次项，而新关系的一次系数非零，因为 $3$ 是单位且 $s^2\ne0$。两条关系在同一个 $R$ 上的代数里分别由 $X$ 和 $Y$ 实现，故其形变带标记同构。若仅作标量平移 $X\mapsto X+c$，新的二次系数为 $-3c$，要保持迹零必有 $c=0$。因此不能只靠这种平移得到新关系。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 题解。** 在纤维积中取 $S=(s,0),T=(0,t)$。一对相容元素的两个常量项必须相同，其他系数彼此独立，故 $1,S,\ldots,S^a,T,\ldots,T^b$ 成为底域基。它们满足 $S^{a+1}=T^{b+1}=ST=0$，而任意多项式按这些关系都可约成上述基的线性组合，于是纤维积正是
$$
k[S,T]/(S^{a+1},T^{b+1},ST).
$$
任意两份带标记形变在 $R_0=k$ 上就是指定的原代数，且其带标记自同构只能是恒等，因此只能用恒等连接图拼接。命题 7.1 构造了拼接表；由定理 7.2，只有一个拼接同构类。这里 $ST=0$ 来自两个分支的系数配对，不是对各侧原参数另加的一个条件。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 题解。** 写 $P=\operatorname{id}+sL$，其中 $L(1)=0,L(x)=y,L(y)=1$。因 $s^3=0$，逆是 $\operatorname{id}-sL+s^2L^2$，所以
$$
P^{-1}(x)=x-sy+s^2 1,\qquad P^{-1}(y)=y-s1.
$$
在原表中 $x^2=xy=y^2=0$，先求三个乘积，再应用 $P$：
$$
\begin{aligned}
m'(x,x)&=P(2s^2 x)=2s^2 x,\\
m'(x,y)&=P(-s x+2s^2 y)=-s x+s^2y,\\
m'(y,y)&=P(-2s y+s^2 1)=-2s y-s^2 1.
\end{aligned}
$$
例如中间一式，原表乘积的两个 $s^2y$ 分别来自 $(-sy)(-s1)$ 与 $(s^2 1)y$。这些等式在特征二也成立。特别是 $m'(x,y)\ne0$，因 $s\ne0$ 且 $x,y$ 是自由基的一部分，原表的该项却为零。$P$ 是原表到**搬动后的表**的代数同构，不是原表到自身的代数自同构。拼接只需要前一种。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 题解。** 在 $R_0$ 上，$s^2=0$，故所有带标记自同构都是乘以 $1+\lambda s$。在 $R_1$ 上，$(u_1-1)s^2=0$ 迫使 $u_1=1+a s^2+b s^3$；其还原群像为 $\{1\}$。在 $R_2$ 上，任意 $u_2=1+c s+e s^2$ 都满足该条件，因此群像是 $1+ks$ 全体。双陪集只有一个，所以可选恒等对齐来表示唯一的拼接类。

对恒等对齐的数据，一对自同构能拼成全局自同构，当且仅当还原相同。现在这就是 $c=0$，没有对 $a,b,e$ 的额外约束。由定理 7.2，这些自同构对无重复地给出拼接代数的所有自同构。两边剩余的修正项相乘都为零（$s^4=0$ 或 $s^3=0$），系数复合按各自相加，故群为 $k^{\oplus3}$ 的加法群。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 题解。** 令 $\ell=r-d$，则 $\ell\ge1$。在共同底环上，允许的缩放系数满足 $(u-1)s^d=0$，因而 $G=1+(s^\ell)$（在 $k[s]/(s^r)$ 中）。在每一边，截断高一阶，所以必须 $u_i\in 1+(s^{\ell+1})$；还原后两个群像都是共同底环中的 $H=1+(s^{\ell+1})$。这里 $H$ 可以是平凡群。$G$ 交换，双陪集就是 $G/H$。取出 $s^\ell$ 的系数给出到 $k$ 加法群的满同态，因为两个修正相乘的最低次数 $2\ell$ 至少为 $\ell+1$；核恰是 $H$。所以代表连接图可取 $X_1\mapsto(1+c s^\ell)X_2$，每个 $c\in k$ 恰表示一类。

在纤维积中取 $q=(s,s),z=(0,s^r)$。一对多项式只允许最高次的系数不同，因此 $1,q,\ldots,q^r,z$ 为基，$q^{r+1}=qz=z^2=0$。相容对 $W=(X_1,(1+c s^\ell)X_2)$ 提升 $x$，又因 $d+\ell=r$、$d+2\ell=r+\ell>r$，
$$
W^2=(s^d,s^d+2c s^r)=q^d+2c z.
$$
由第六章的幂基，这就是对应拼接形变的关系。不同 $c$ 的类已由双陪集判据区分；也可用定理 6.4 直接比较：任一近于 $1$ 的单位与 $z$ 相乘仍为 $z$，与 $q^d$ 相乘不能产生 $z$ 分量，故乘其平方也不改变 $2c z$ 的系数。因 $2$ 为单位，$c$ 不可改动。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 题解。** $R_1,R_2$ 在 $R_0$ 中的像只交于常量，所以纤维积是 $k$，唯一可能的形变是原代数，其还原数据的连接图为恒等。定理 6.4 给出两边的带标记自同构，在 $R_0$ 上分别是缩放 $1+\lambda s$ 和 $1+\mu t$。三元数据要和恒等连接图同构，必须有
$$
1+\lambda s=(1+\mu t)(1+\alpha s+\beta t+\gamma v)
=1+\alpha s+(\beta+\mu)t+\gamma v.
$$
等式用到所有正次数的一次单项式两两乘积为零。比较 $v$ 系数，必有 $\gamma=0$。反过来若 $\gamma=0$，取 $\lambda=\alpha,\ \mu=-\beta$ 就满足等式，且两侧缩放确实分别来自两边的自同构。于是给出了从该数据到恒等对齐数据的箭头，说明它正能由原代数拼出。这个必要性不借用定理 7.2 的存在部分，因为两边的底环映射都不是满射。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 题解。** 在 $k[x,y]$ 中，$x^2k[x,y]$ 包含且仅包含每个单项式的 $x$ 指数至少为 $2$ 的多项式，所以可取补空间 $W=k[y]\oplus xk[y]$。由引理 8.1，$y^j,xy^j$（$j\ge0$）是所需 $R$-基。关系给 $x^2=-txy-t^2y$，于是
$$
x^3=-t x^2y-t^2xy=t^2xy^2-t^2xy.
$$
再乘 $x$ 得 $x^4=t^2x^2(y^2-y)=0$，因为 $x^2$ 的表达式已经有因子 $t$，而 $t^3=0$。$x^3$ 中出现的两个基向量不同，不能把它们合并为零。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 题解。** $(f,\partial_x f,\partial_y f)=(xy,y,x)=(x,y)$，故 $T_f\cong k$，$g$ 的类正是常数 $g(0,0)$。按定理 8.3，平凡当且仅当此常数为零。对于指定方程，取
$$
x\mapsto x-\varepsilon(x+y),\qquad y\mapsto y-\varepsilon x.
$$
乘积的改变量为 $-\varepsilon(xy+y^2+x^2)$，而原来乘着 $\varepsilon$ 的项在代换下不变；相加只剩 $xy+\varepsilon$。代换与恒等只差双数项，有反向加回同样一阶项的逆，因此确给出带标记同构。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 题解。** 偏导为 $-3x^2,2y$。在特征 $2$ 时，偏导理想是 $(x^2)$，把 $f$ 加进去后是 $(x^2,y^2)$，所以 $1,x,y,xy$ 是一组基。在特征 $3$ 时，偏导理想是 $(y)$；把 $f$ 加进去后得到 $(y,x^3)$，故基为 $1,x,x^2$。若只商掉特征 $3$ 的偏导，结果会是 $k[x]$，里面 $x^3$ 并未消失。但 $x^3=y^2-f$ 模 $(y)$ 等于 $-f$；乘方程单位已经能改变这个方向，所以不能把它留在形变空间里。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 题解。** 偏导为 $2x,3y^2,4z^3$，它们生成 $(x,y^2,z^3)$，也包含 $f$。故剩下的基是
$$
1,\ z,\ z^2,\ y,\ yz,\ yz^2.
$$
给出的 $g$ 只有最后一项 $yz^2$ 不落在这个理想中。具体代入
$$
x\mapsto x-\varepsilon z/2,\qquad y\mapsto y-\varepsilon z/3,\qquad z\mapsto z-\varepsilon/4.
$$
它把 $f$ 改变 $-\varepsilon(xz+y^2z+z^3)$；$\varepsilon g$ 不会再发生一次变化，因此新方程是 $f+\varepsilon yz^2$。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 题解。** 若 $h=fv$，则 $\varepsilon h$ 已在理想 $(f)$ 中，故 $B=S_R/(f)$，由引理 8.1 平坦。若 $h\notin(f)$，其类 $\bar h\in B/\varepsilon B=S/(f)$ 非零，但 $\varepsilon h=0$ 在 $B$ 中成立。若 $B$ 平坦，把理想包含 $(\varepsilon)\hookrightarrow R$ 与 $B$ 张量应得到单射；这个箭头等同于 $\bar b\mapsto\varepsilon b$，却杀掉了 $\bar h$，矛盾。所以非零类必破坏平坦性，零类不增加任何关系。若两个 $h$ 相差 $fv$，那么它们的 $\varepsilon$ 倍也相差原关系的倍数，所得商甚至是同一个。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 题解。** 方程 $F'(p)=2(1+t^2)p+t=0$ 给出
$$
p=-\frac{t}{2(1+t^2)}=-\frac t2+\frac{t^3}2,\qquad
c=F(p)=t^2-\frac{t^2}{4(1+t^2)}=\frac34t^2.
$$
前两个分式合法，因为 $2$ 与 $1+t^2$ 都是单位，最后一步用了 $t^4=0$。令 $a=1-\tfrac12t^2$，则 $(1+t^2)a^2=1$。代换 $x\mapsto p+a x$，线性项因 $F'(p)=0$ 消失，二次项恰为 $x^2$，故得到 $x^2+\tfrac34t^2$。代换还原为恒等。$c$ 非零，由定理 9.4，形变不平凡。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 题解。** 代换 $x\mapsto x-ty^2,\ y\mapsto y-tx^2$ 把 $xy$ 变为
$$
(x-ty^2)(y-tx^2)=xy-t(x^3+y^3)
$$
（$t^2=0$）。原来乘着 $t$ 的两项在这个代换下不变，因此相消后只剩 $xy$。代换模 $t$ 为恒等，反号代换给出逆。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 题解。** 取 $u=1+2t$，则 $t^2+2t^3=ut^2$。可取
$$
a=1+t-\tfrac12t^2+\tfrac12t^3,\qquad a^2=1+2t.
$$
代入 $\mathbf x\mapsto a\mathbf x$，把 $q+t^2+2t^3$ 送到 $u(q+t^2)$，于是前两个商带标记同构。最后一个和前两个的参数都生成理想 $(t^2)$，但乘任何 $1+tR$ 中的单位都不改变参数的 $t^2$ 系数；前两个该系数为 $1$，最后一个为 $2$。故定理 9.4 排除最后一个与前两个的等价。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 题解。** 这里 $T_f=k[[x]]/(x^2,\partial_x x^2)=k[[x]]/(x^2)$，因为 $2x=0$。$x^2+tx$ 的一次方向为 $[x]$，而 $x^2+c$ 的方向为某个常数；$1,x$ 是基，所以 $[x]$ 不等于任何常数方向，由定理 8.3 无带标记同构。与此同时，$F'(x)=t\ne0$ 是常数，根本没有落在 $(t)$ 内的临界点，而标准形的导数为零。定理 9.2 的消去法需要可逆的 $2Q$；本题它是零，无法把误差写成可由坐标变化消去的那一项。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 题解。** 由 $F=(x+t)(y+s)-st$，临界点为 $(-t,-s)$，临界值为 $-st$。在 $s=0$ 和 $t=0$ 的底变换中，参数均为零，平移已把方程化为 $xy$。沿对角线，参数为 $-u^2$，在 $k[u]/(u^3)$ 中非零，所以不平凡。原环中的 $st$ 也非零，它是二次补空间中的一个基单项式，故原形变不平凡。这里丢失的是一个混合参数，不是说两轴上的形变无法同时延拓；显式方程 $F$ 已给出一份同时延拓。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**练习 10.1 解答。** 特殊纤维的 $(x^2,y^2)$ 是正则序列：先在整环中乘 $x^2$，取商后以 $1,x$ 为 $k[y]$ 的自由基，乘 $y^2$ 仍单射。由定理 10.2，新商为自由 $R$-模。$1,x,y,xy$ 在特殊纤维是基，故由自由模比较，四个提升本身为 $R$-基。用 $x^2=-\varepsilon y$、$y^2=-\varepsilon x-\varepsilon^2$ 得
$$
x^2y^2=(-\varepsilon y)(-\varepsilon x-\varepsilon^2)=\varepsilon^2xy,\qquad
x^4=\varepsilon^2 y^2=0 .
$$
所以相对于所给基的坐标分别为 $(0,0,0,\varepsilon^2)$ 与 $(0,0,0,0)$。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**练习 10.2 解答。** 在模 $x^2$ 后，$x$ 的类非零，却被 $xy$ 杀死，所以第二项不正则。在提升后的商 $B$ 中，$x^2=-\varepsilon$、$xy=0$，相乘得 $\varepsilon y=-x^2y=0$。然而 $y$ 在特殊纤维 $k[x,y]/(x^2,xy)$ 中不为零。若 $B$ 平坦，则 $(\varepsilon)\hookrightarrow R$ 张量后仍单射；按 $(\varepsilon)\otimes_R B\cong B/\varepsilon B$，此单射就是将剩余类 $\bar b$ 送到 $\varepsilon b$。它不能杀掉 $\bar y$，与刚得到的事实矛盾。因此商不平坦。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**练习 10.3 解答。** Jacobian 矩阵为 $\operatorname{diag}(2x,3y^2)$，而 $A$ 有基 $x^iy^j$（$0\le i<2,\,0\le j<3$），维数为六。若特征不为 $2,3$，则
$$
T^1=A/(x)\oplus A/(y^2),
$$
两部分分别有基 $1,y,y^2$ 与 $1,x,y,xy$，总维数为七。若特征为二，第一列变零，第二列仍生成第二分量中的 $(y^2)$，故 $T^1=A\oplus A/(y^2)$，维数十。若特征为三，第二列变零、第一列仍生成 $(x)$，所以 $T^1=A/(x)\oplus A$，维数九。变化来自导数的系数在底域中变为零，并非平坦提升定理失效。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**练习 10.4 解答。** 在 $A$ 中 $y=x^2$，因此 $A\cong k[x]/(x^4)$。Jacobian 两列为 $(-2x,0)^{\mathsf T}$ 与 $(1,2y)^{\mathsf T}$。先模掉第二列生成的子模，借 $(u,v)\mapsto v-2yu$ 把商识别为 $A$；第一列的像为 $4xy=4x^3$，所以 $T^1\cong A/(x^3)=k[x]/(x^3)$。对扰动后的方程，从 $y-x^2+\varepsilon=0$ 得 $y=x^2-\varepsilon$，代入 $y^2=0$ 得
$$
x^4-2\varepsilon x^2=0.
$$
故这一扰动在单方程中的一阶方向为 $-2x^2$，在商 $k[x]/(x^3)$ 中仍为非零。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**练习 10.5 解答。** 两组方程都还原为正则序列 $x^2,y^2$，故定理 10.2 保证平坦；令 $\delta=0$ 后两组呈示一致。若在 $R'$ 上带标记同构，再令 $\varepsilon=0$ 必仍带标记同构。但在双数 $k[\delta]/(\delta^2)$ 上，两者的扰动差为 $(0,1)$。特殊纤维 $A=k[x,y]/(x^2,y^2)$ 的 Jacobian 为 $\operatorname{diag}(2x,2y)$；第二分量的像包含于理想 $(y)$，而 $1\notin(y)$，即使特征为二也同样非零。因此 $(0,1)$ 在余核中不是零，由定理 10.3 得矛盾。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**练习 11.1 解答。** 第十章给 $T^1=A/(x)\oplus A/(y^2)$。可选第一分量的代表 $1,y,y^2$，第二分量的代表 $1,y,x,xy$。对应形式族为
$$
F_1=x^2+\alpha_0+\alpha_1y+\alpha_2y^2,\qquad
F_2=y^3+\beta_0+\beta_1y+\beta_2x+\beta_3xy .
$$
当七个参数取在任何 Artin 底的极大理想中，特殊纤维仍为 $x^2,y^3$。这是正则序列，因为模 $x^2$ 的环是 $k[y]$ 上的秩二自由模，乘 $y^3$ 单射。故第十章保证整个族的每个 Artin 点都是自由、因而平坦；第十一章又证明任意带标记形变都可在这样的七个参数处取得。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**练习 11.2 解答。** 先代入 $x\mapsto x-\varepsilon/2$、$y\mapsto y-\varepsilon/2$。在忽略 $\varepsilon^3$ 后，两式变为
$$
x^2+\varepsilon y+\varepsilon^2(xy-3/4),\qquad
y^2-\varepsilon^2/4 .
$$
再作 $x\mapsto x-\varepsilon^2y/2$，只需关注它对首项 $x^2$ 的改动：新的一项 $-\varepsilon^2xy$ 抵消原来的混合项。于是归一方程为
$$
x^2+\varepsilon y-\tfrac34\varepsilon^2,\qquad y^2-\tfrac14\varepsilon^2 .
$$
对 $A=k[x,y]/(x^2,y^2)$，Jacobian 余核为 $A/(x)\oplus A/(y)$。第一分量只剩 $1,y$ 的系数，第二分量只剩 $1$ 的系数，正好都落在选定基方向。两次代换模极大理想为恒等，故保留标记。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**练习 11.3 解答。** 先任取原参数 $b$ 在 $\mathfrak m_{R'}$ 的提升 $\widetilde b$，则原方程与 $\mathcal F(\widetilde b)$ 的差 $D$ 的系数都在 $J$ 中。因为 $\mathfrak m_{R'}J=0$，可在 $k$-空间 $J$ 上逐个系数使用 $T^1$ 的基，精确写成
$$
D=\sum_\ell \Delta b_\ell g^{(\ell)}+J_f^{\mathrm{poly}}a+C f ,
$$
其中 $\Delta b_\ell,a,C$ 的系数都在 $J$ 中。$J\subseteq\mathfrak m_{R'}$，故 $J^2=0$。作 $x_j\mapsto x_j-a_j$，恰消去 $J_f^{\mathrm{poly}}a$；对其余项产生的二阶误差都是零。再乘 $I-C$ 消去 $Cf$，得 $\mathcal F(\widetilde b+\Delta b)$。上述代换和矩阵模 $J$ 均为恒等，且新参数仍还原为原来的 $b$。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**练习 11.4 解答。** 令 $u=1-\frac{a}{m}\varepsilon$，它是单位，且 $u^m=1-a\varepsilon+O(\varepsilon^2)$。于是
$$
u^m(\varepsilon+a\varepsilon^2)=\varepsilon
\quad\text{于 }k[\varepsilon]/(\varepsilon^3).
$$
故将第一个商的 $x$ 送到第二个商中的 $ux$ 给出同构，逆用单位 $u^{-1}$，且模 $\varepsilon$ 为恒等。两个参数的相同一阶分量都是 $\varepsilon$；推论 11.2 限制的是覆盖整个 $T^1\cong k[x]/(x^{m-1})$ 所需的一阶独立参数个数，并没有断言二阶或更高阶的参数唯一。这里的同构只改变了同一一阶方向上的更高项。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**练习 11.5 解答。** 对 $f=(x,y)$，Jacobian 是 $2\times2$ 恒等矩阵，所以 $T^1=0$。定理 11.1 中无需任何形式参数，所有 Artin 形变都与 $R[x,y]/(x,y)=R$ 带标记同构。对显式例子，由第一条得 $x=-\varepsilon y$，代入第二条得 $(1-\varepsilon^3)y+\varepsilon=0$，于是 $y=-\varepsilon$、$x=\varepsilon^2$。这些值也满足原两式，所以评价映射到 $R$ 与常数包含互逆，商确为 $R$。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 解答。** 每个形式参数可任意取在 $\mathfrak m_R=(\varepsilon)$，该理想有 $k$-基 $\varepsilon,\ldots,\varepsilon^{d-1}$，故有 $q^{d-1}$ 个值。代入时所有总次数至少 $d$ 的项都消失，因此任意参数组确实给一个局部连续态射，计数为 $q^{\mu(d-1)}$。截断到 $\varepsilon^{d-1}=0$ 后，每个参数的最低 $d-2$ 个系数固定，$\varepsilon^{d-1}$ 的系数仍在 $k$ 中任取，所以有 $q^\mu$ 种提升。这数的是态射，不是形变的同构类。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 解答。** $I=(s^2,t^3)$ 在 $R'$ 中由 $s^2,s^3,s^2t,t^3$ 线性张成；所有总次数至少四的单项式消失。因此 $\mathfrak m'I$ 的基是 $s^3,s^2t$，而 $(\mathfrak m')^2I=0$。分解
$$
R'\twoheadrightarrow R'/(s^3,s^2t)\twoheadrightarrow R
$$
中，第一步的核基为 $s^3,s^2t$，第二步的核基为 $s^2,t^3$ 在中间环里的像。第一步的核被出发环中所有正次数元素杀死；第二步的核乘 $s$ 或 $t$ 也为零，因所得次数三项 $s^3,s^2t$ 已被中间环杀掉，次数四项原先就为零。所以两步均为小扩张。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 解答。** Jacobian 在 $A$ 中为 $\operatorname{diag}(2x,2y)$。余核为 $A/(x)\oplus A/(y)$，方向可选 $(1,0),(y,0),(0,1),(0,x)$。给定旧参数依次为 $(\varepsilon,0,0,\varepsilon)$。在新底上代入
$$
x\mapsto x-\tfrac12\varepsilon^2,\qquad
y\mapsto y-\tfrac12\varepsilon^2 .
$$
第一条方程的 $x^2$ 贡献 $-\varepsilon^2x$，第二条的 $y^2$ 贡献 $-\varepsilon^2y$，其余代换误差都因 $\varepsilon^3=0$ 而消失。因此所得方程为
$$
x^2+\varepsilon+\varepsilon^2y,\qquad y^2+\varepsilon x,
$$
新参数为 $(\varepsilon,\varepsilon^2,0,\varepsilon)$，还原正是指定的旧参数。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 解答。** 直接平方，
$$
((1+\varepsilon)Y)^2
=(1+2\varepsilon+\varepsilon^2)\varepsilon
=\varepsilon+2\varepsilon^2 .
$$
故取 $b'=\varepsilon+2\varepsilon^2$ 就得到保留旧同构的提升；生成元的线性系数是单位，所以映射确为带标记同构。一般另一种同像的提升仍只能写成 $(1+\varepsilon)Y+\varepsilon^2(a+bY)$，其中 $a,b\in k$。平方后，常数项仍是 $\varepsilon+2\varepsilon^2$；额外项只可能在 $Y$ 的系数上产生 $2a\varepsilon^2Y$，因为 $Y^2=\varepsilon$。这既不能改掉常数中的 $2\varepsilon^2$，也不能由与 $Y$ 无关的参数吸收。故在指定的旧同构下，不能用 $b'=\varepsilon$。若只关心对象在旧底的同构类，不指定旧同构，取 $X'\mapsto Y$ 与 $b'=\varepsilon$ 当然也给出一个提升。这两种问题不同。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 解答。** 方程的 Jacobian 为 $(2x,0)$，所以余核为 $A/(x)=k[y]$，在 $k$ 上无限维。只有 $\mu$ 个形式参数的族，在双数底上给出的类在线性张成至多 $\mu$ 个一阶方向的子空间中，不能涵盖 $1,y,y^2,\ldots$ 的任意线性组合。另一方面 $x^2$ 是正则序列的一项。每个带标记形变由提升这一方程得到，而沿 Artin 满射可逐系数抬升它，抬升后的方程按第十章定理 10.2 仍平坦。对象可以逐个无障碍抬升，与全部对象能否由有限维参数描述是两件事。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**练习 13.1 解答。** 由命题 13.1 取零参数及每个 $e=1,2,3$ 下的参数 $c\varepsilon^e$（$c=1,2$），共 $1+3\cdot2=7$ 个类。零参数时缩放群为 $1+\varepsilon R_4$，其自由系数有 $\varepsilon,\varepsilon^2,\varepsilon^3$ 三项，自同构数为 $3^3=27$。$d=\varepsilon^2$ 时 $(u-1)d=0$ 要求 $u-1\in\varepsilon^2R_4$，只剩末两级系数，故自同构数为 $3^2=9$。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**练习 13.2 解答。** 在标准模型 $Y^2=\varepsilon^2$ 里，$(1+\varepsilon)^2Y^2=\varepsilon^2+2\varepsilon^3$，因为 $\varepsilon^4=0$。因此从第一个参数的模型到第二个模型，送生成元 $X\mapsto(1+\varepsilon)Y$ 给带标记同构。第三个参数在 $\varepsilon^2$ 处首系数是 $2$，前两个的首系数均为 $1$。余数为 $1$ 的单位乘法不能改变首个非零系数，故第三个是另一个类。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**练习 13.3 解答。** 取 $v=(\varepsilon,\varepsilon)$、$z=(0,\varepsilon^3)$，比较 $X^2=v$ 与 $X^2=v+z$。左边都是 $\varepsilon$；右边的第二个为 $\varepsilon+\varepsilon^3$。在 $Y^2=\varepsilon$ 的 $R_4$ 代数里，
$$
\bigl((1+\tfrac12\varepsilon^2)Y\bigr)^2
=(1+\varepsilon^2)\varepsilon=\varepsilon+\varepsilon^3 ,
$$
所以送第二个模型的生成元到这个元素即可。若全局有带标记同构，(13.2) 要求通过余数为 $1$ 的单位把 $v$ 与 $v+z$ 相互变换。但任何这种单位乘 $v$ 只产生 $v^2,v^3$ 的额外项，不能产生 $z$；而 $v^2,v^3,z$ 线性无关。所以右边的缩放虽能在限制后完成识别，却不是可以使两个全局参数相等的配对缩放。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**练习 13.4 解答。** 在 $R_4$ 中 $\varepsilon^2$ 的零化理想为 $\varepsilon^2R_4$，故自同构系数形如 $1+a\varepsilon^2+b\varepsilon^3$。在 $R_3$ 中它的零化理想为 $\varepsilon R_3$，自同构系数为 $1+c\varepsilon+d\varepsilon^2$。还原像恰是 $1+a\varepsilon^2$，核恰是 $1+b\varepsilon^3$。例如 $1+\varepsilon$ 在 $R_3$ 中确给自同构，因为 $(1+\varepsilon-1)\varepsilon^2=0$；但是还原像中所有 $\varepsilon$ 项系数为零，所以它不能从 $R_4$ 上同一关系的自同构还原。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**练习 13.5 解答。** 在 $R=R_1\times_k R_2$ 中，极大理想就是 $\mathfrak m_{R_1}\times\mathfrak m_{R_2}$：两个分量的剩余都是零，配对条件自动满足。同样，$1+\mathfrak m_R=(1+\mathfrak m_{R_1})\times(1+\mathfrak m_{R_2})$，因为每个分量的余数都是 $1$。任意一对参数可配成一个参数，故限制到两边的映射满射；若两对参数在每边分别由单位乘法等价，可把两个单位直接配成纤维积上的单位，使两对参数全局等价，故也单射。在定理 13.3 中，单位还要在有非零幂零元的 $R_n$ 上相等，两边独立可用的缩放不必能配在一起；这里没有这个额外约束。

</div>

<div data-mb-solution="deformation-schlessinger-infinite-tangent-answer" data-mb-for="deformation-schlessinger-infinite-tangent">

**练习 13.6 解答。** $x^2$ 是 $k[x,y]$ 中的非零因子。由定理 10.2，每个平坦形变可用一个提升方程呈示，而沿 Artin 满射再抬起该方程的所有系数即得平坦提升。由于 $\operatorname{char}k\ne2$，Jacobian 映射 $D^{\oplus2}\to D$ 为 $(u,v)\mapsto 2xu$，故其余核是 $D/(x)\cong k[y]$。在双数的纤维积上，两份方程可写成 $x^2+\varepsilon_1g+\varepsilon_2h$。将 $\varepsilon_i$ 都送到 $\varepsilon$ 后得到系数 $g+h$，缩放 $\varepsilon$ 则按同一标量缩放系数。这说明得到的是一阶切空间的向量结构。

$k[y]$ 在 $k$ 上无限维，故 (H3) 失败。若 $T$ 完备 Noether 且剩余域为 $k$，则 $h_T(k[\varepsilon]/(\varepsilon^2))$ 是有限维空间 $\mathfrak m_T/\mathfrak m_T^2$ 的对偶，也就不可能给出 hull 所需的切空间双射。

</div>

<div data-mb-solution="deformation-schlessinger-matrix-rigidity-answer" data-mb-for="deformation-schlessinger-matrix-rigidity">

**练习 13.7 解答。** 对矩阵单位 $a=E_{rs}$，两边张量和均为 $E_{r1}\otimes E_{1s}$，故题给恒等式对所有 $a$ 成立。另外 $\sum_i E_{i1}E_{1i}=1$。设 $g(a)=\sum_i E_{i1}f(E_{1i},a)$，有 $g(1)=0$。记通常的 Hochschild 微分为 $d$，则
$$
(dg)(a,b)=\sum_i E_{i1}\bigl(f(E_{1i}a,b)-f(E_{1i},ab)+f(E_{1i},a)b\bigr).
$$
因为 $(df)(E_{1i},a,b)=0$，括号等于 $E_{1i}f(a,b)$，故 $dg=f$。于是 $HH^2(D,D)=0$。

由命题 13.4 与 Schlessinger 判据，$F$ 有 hull $h_T\to F$。切空间为零迫使 $\mathfrak m_T/\mathfrak m_T^2=0$，由 Noether 性和 Nakayama 引理得 $\mathfrak m_T=0$，即 $T=k$。对任意 $R\twoheadrightarrow k$，hull 的形式光滑性使单点 $h_k(R)$ 满射到 $F(R)$，故 $F$ 由 $k$ 形式代表。另一方面，在常值双数形变上用 $1+\varepsilon E_{12}$ 共轭，模 $\varepsilon$ 为恒等，却把 $E_{11}$ 送到 $E_{11}-\varepsilon E_{12}$。这是一个非恒等的带标记自同构。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**1.** $T^{-1}=1-sg$。先展开
$$
\mu(Ta,Tb)=\mu_0(a,b)+s\bigl(\alpha_1(a,b)+\mu_0(ga,b)+\mu_0(a,gb)\bigr).
$$
再作用 $1-sg$，一阶多出 $-s g\mu_0(a,b)$，总和即 $s\,dg(a,b)$。因此对本文采用的拉回乘法约定是 $+dg$；若把 $T$ 和 $T^{-1}$ 反过来定义坐标作用，一阶会换号。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**2.** 从 $\ell=-KP((x+\ell)\circ(x+\ell))$ 中按总次数取项，得
$$
\ell_2=-KP(x\circ x),\qquad
\ell_3=-KP(x\circ\ell_2+\ell_2\circ x).
$$
二次时只用一次参数 $x$，第一次调用已解出的系数发生在三次；$\ell_2\circ\ell_2$ 要到四次才出现。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**3.** 一条规范化二元上链只由 $f(z,z)=a+bz$ 决定。在三元组 $(z,z,z)$ 上，$df=f(z,z)z-zf(z,z)=0$；含单位的三元组自动为零，故全体 $C^2$ 都闭。若一元上链 $g(z)=c+ez$，则 $dg(z,z)=2cz$，所以 $B^2$ 正是取值为 $kz$ 的方向，可取 $U^2$ 为 $f(z,z)=1$ 的张成空间，且 $L^2=0$。因此切片式为 $z^2=t$，$t\in\mathfrak m_R$；它是 $R[z]/(z^2-t)$ 的乘法，对所有 $t$ 都结合。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**4.** 若 $HH^2(A)=0$，可以取 $U^2=0$。命题 14.1 先把任一形变放进切片，此时 $x=0$。定理 14.2 的递推中 $\ell=0$ 是一个解，因唯一性别无他解。所以切片代表的乘法就是 $\mu_0$ 扩张到 $R$，换基保持单位与原标记，结论成立。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**5.** 从零迭代一次得 $-t^2$，两次得 $-t^2-t^4$，再代入时到四次不变。解二次式 $\ell^2+\ell+t^2=0$，用常数项为一的形式平方根，
$$
\ell=\frac{-1+\sqrt{1-4t^2}}2=-t^2-t^4+O(t^6).
$$
另一条根 $\frac{-1-\sqrt{1-4t^2}}2$ 常数项为 $-1$，不在 $t k[[t]]$；递推的唯一性是指指定极大理想内的解，不是无条件唯一。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**1.** $|\alpha|=1,|d\alpha|=2$，所以
$$
d[\alpha,\alpha]=[d\alpha,\alpha]-[\alpha,d\alpha]=-2[\alpha,d\alpha].
$$
由 $d^2=0$ 得 $d\Omega=-[\alpha,d\alpha]$。另一方面 $[\alpha,[\alpha,\alpha]]=0$（分次 Jacobi 恒等式，特征零），于是 $[\alpha,\Omega]=[\alpha,d\alpha]$。相加为零。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**2.** 二元插入在这里是
$$
(f\circ f)(x,x,x)=f(f(x,x),x)-f(x,f(x,x))=f(y,x)-f(x,y)=y.
$$
二阶结合条件是 $dg+f\circ f=0$。任何 $g$ 都有 $dg(x,x,x)=g(x,x)x-xg(x,x)=0$，一方面中间有 $x^2$ 的项消失，另一方面旧代数交换。故该输入处的二阶条件会要求 $y=0$，矛盾。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**3.** 此时 $U^3=0$，定理 15.2 证明没有剩余方程，故 $T=k[[t_1,\ldots,t_b]]$。任给 $R$ 上形变，定理 14.2 及切片正规化提供一个参数 $x$；小扩张上回取各参数的任意极大理想提升，就得到形变延伸。不同参数提升可给不同的形变，也可给同构形变，所以没有唯一性。例如 $k[z]/(z^2)$ 的平凡特殊纤维在双数底有 $z^2=t$ 的不同一阶类，已足以说明不应推出唯一延伸。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**4.** 令 $z\mapsto(1-\tfrac c2s)z'$。在 $R$ 中
$$
(1-\tfrac c2s)^2(s+cs^2)=s,
$$
因为二次修正恰抵消且 $s^3=0$。系数是余数为一的单位，故映射可逆、特殊纤维为恒等且保持单位。若 $c\ne0$，切片参数 $s$ 与 $s+cs^2$ 明显不同，但两乘法带标记同构，说明参数底到同构类的映射在此底上并非双射。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**5.** $I^2=0$ 给 $g^2=0$，所以 $(1+g)(1-g)=1$。拉回新乘法时，含两个 $g$ 的项为零，含一个 $g$ 与一个形变系数的项在 $I\mathfrak m_{R'}=0$ 中也消失，只剩由旧乘法与 $g$ 组成的 $dg$。它属于 $B^2\otimes I$，可用来消掉新底上的边缘分量；还原到 $R$ 时 $I$ 全为零，因此新底的修正不改变下方已经选定的乘法和参数。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**练习 16.1 解答。** 在 Laurent 环中 $x$ 可逆，而 $x+\varepsilon(x^{-2}+2x)$ 是 $x$ 乘上形如 $1+\varepsilon b$ 的可逆元，故代入确定 Laurent 代数映射。利用 $\varepsilon^2=0$，
$$
\sigma(x^{-1})
=(x+\varepsilon(x^{-2}+2x))^{-1}
=x^{-1}-\varepsilon(x^{-4}+2x^{-1}).
$$
令 $d=(x^{-2}+2x)\partial_x$，它是 Laurent 环的导子。此映射就是 $\mathrm{id}+\varepsilon d$，逆为 $\mathrm{id}-\varepsilon d$，因此 $\sigma^{-1}(x)=x-\varepsilon(x^{-2}+2x)$。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**练习 16.2 解答。** 取 $v_0=-x^5\partial_x$，并在第二张图取 $v_\infty=-(w^5+w)\partial_w$。因为 $\partial_w=-x^2\partial_x$，第二个导子在交集上等于 $(x^{-3}+x)\partial_x$，故 $v_\infty-v_0=d_{0\infty}$。应用两张图的坐标改动 $\mathrm{id}+\varepsilon v_0$ 和 $\mathrm{id}+\varepsilon v_\infty$。新过渡导子是 $d_{0\infty}+v_0-v_\infty=0$，所求同构还原为特殊纤维的恒等。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**练习 16.3 解答。** 方程是首一二次式，长除法给 $1,x$ 为 $B$ 的 $R_\varepsilon$-基，故 $B$ 平坦。若带标记平凡，就有一个还原为 $x$ 的元素 $X$ 满足 $X^2=0$。任一这样的元素写作 $X=x+\varepsilon(a+bx)$，其中 $a,b\in k$。利用 $x^2=\varepsilon$ 得
$$
X^2=\varepsilon+2\varepsilon a x.
$$
在自由基 $1,x$ 的表达中，常数系数 $\varepsilon$ 非零，即使特征为二也不消失。故不存在此 $X$。这不是平坦性或标记的失败，而是特殊纤维不光滑：命题 16.1 用到的坐标环形式光滑性在此恰因恒等映射不能抬升为截面而失败。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**练习 16.4 解答。** 取 $v_0=-x^2D$，$v_\infty=zD$。二者各在要求的仿射图上正则；在交集上 $z=x^{-2}y$。因而 $d_{0\infty}+v_0-v_\infty=(x^{-1}y)D$，这就是缺少的 Laurent 次数。归一后的过渡对 $x$ 作
$$
x\longmapsto x+2\varepsilon x^{-1}y^2=x+2\varepsilon(x^2-1).
$$
尽管这个 $x$ 的偏差看起来只含普通多项式，过渡还必须作用于 $y$；能否换坐标消去由整个导子在全局生成元 $D$ 下的系数判定，而非仅由它作用于 $x$ 的结果判定。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**练习 16.5 解答。** 矩阵模 $\varepsilon$ 为单位阵，因此可逆；其在齐次坐标 $[X:Y]$ 的作用给 $x=X/Y$ 的拉回
$$
x\longmapsto\frac{(1+\varepsilon a)x+\varepsilon b}{1+\varepsilon d+\varepsilon cx}
=x+\varepsilon\bigl(b+(a-d)x-cx^2\bigr).
$$
任给全局导子 $(\alpha+\beta x+\gamma x^2)\partial_x$，令 $b=\alpha,\ a=\beta,\ d=0,\ c=-\gamma$ 即得对应变换。若作用为恒等，三个系数必须各为零，即 $b=c=0,\ a=d$；反过来这是标量矩阵，作用为恒等。因此局部表达给出的三个自由方向全都来自这类齐次变换。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**练习 17.1 解答。** $x+\varepsilon p(x)+\varepsilon^2r(x)$ 可逆，因为除以 $x$ 后变成 $1$ 加幂零元。因此可代入 Laurent 多项式，得到在特殊纤维上为恒等的自映射。令
$$
x_*=x-\varepsilon p(x)+\varepsilon^2\bigl(p'(x)p(x)-r(x)\bigr).
$$
把 $x$ 换成 $x_*$ 时 $p(x_*)=p(x)-\varepsilon p'(x)p(x)\bmod\varepsilon^2$，且 $r(x_*)=r(x)\bmod\varepsilon$。这条一次展开对负幂也成立，由 $(x+\varepsilon u)^{-1}=x^{-1}-\varepsilon u x^{-2}\bmod\varepsilon^2$ 以及乘法得到。代入 $x_*+\varepsilon p(x_*)+\varepsilon^2r(x_*)$ 恰得 $x$。原映射由引理 17.1 的幂零线性逆论证可逆，所以 $x_*$ 是其逆在 $x$ 上的值。任一提升的 $x$ 的像必须和旧值相差唯一的 $\varepsilon^2 r(x)$，反过来每个这样的差已证明可行。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**练习 17.2 解答。** 平移复合使增量相加，故误差 $c_{012}=(2+3-1)\varepsilon\partial_x=4\varepsilon\partial_x$，此处把 $\varepsilon$ 看作 $I$ 的基。取 $b_{02}=4\varepsilon\partial_x$，其余为零；在三重交上 $\delta b=b_{12}-b_{02}+b_{01}=-4\varepsilon\partial_x$。于是三个新过渡的平移量分别为 $2\varepsilon,3\varepsilon,5\varepsilon$。在第 $0,1,2$ 张图上再用平移量分别为 $0,2\varepsilon,5\varepsilon$ 的坐标变换，按 $a_i \widetilde g'_{ij} a_j^{-1}$ 计算，三个量都变为零。所有平移都模 $\varepsilon$ 为恒等，因此各已局部化的多项式的像仍可逆，确是各自开上的代数同构。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**练习 17.3 解答。** 将 $V$ 延拓为 $k[\varepsilon]/(\varepsilon^3)$-线性导子，令
$$
\widetilde g=\mathrm{id}+\varepsilon V+\tfrac12\varepsilon^2 V^2.
$$
由 Leibniz 公式的二次迭代，
$$
V^2(fh)=V^2(f)h+2V(f)V(h)+fV^2(h).
$$
所以乘积的 $\varepsilon^2$ 项正好等于 $\widetilde g(f)\widetilde g(h)$ 的二次项；一次项由导子公式相等。逆是 $\mathrm{id}-\varepsilon V+\tfrac12\varepsilon^2 V^2$，各次相乘到二阶恰消。这里只有两张图，任取此过渡即可拼出提升。其他提升的过渡可代表为
$$
\widetilde g_\lambda=(\mathrm{id}+\lambda\varepsilon^2 V)\widetilde g
\qquad(\lambda\in k).
$$
这是因为 $H^1(E,\mathcal T_E)\otimes_k(\varepsilon^2)$ 由 $[V]\otimes\varepsilon^2$ 生成。两系数之差若来自保持旧坐标的同构，就必须是 Čech 边界；非零倍的 $x^{-1}y$ 无法由各张图的系数相减得到。故 $\lambda\ne\lambda'$ 给不同相对同构类。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**练习 17.4 解答。** 首先 $h_v^{-1}(x)=(1-vt^2)x$，$g_u^{-1}(x)=x-ut$。于是
$$
g_u h_v g_u^{-1}h_v^{-1}(x)
=g_u\bigl((1-vt^2)((1+vt^2)x-ut)\bigr)
=x+uvt^3.
$$
因为 $k$ 为域，这个交换子为恒等恰在 $u=0$ 或 $v=0$ 时成立。原满射经 $k[t]/(t^3)$ 分成两步，第一步的核 $(t^3)$，第二步的核 $(t^2)/(t^3)$，都被各出发环的极大理想杀死。交换子的偏差恰在第一步的核内，在第二步的出发环上已经为零。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**练习 17.5 解答。** 写 $\mathfrak m=(s,t)$，依次看 $R/\mathfrak m^j$，$j=1,2,3,4$；相邻还原的核 $\mathfrak m^{j-1}/\mathfrak m^j$ 都给小扩张。假设已选好 $X_{R/\mathfrak m^{j-1}}$ 到平凡模型的同构。将这个同构的逆作为平凡模型还原后到旧形变的指定同构；给定形变的高一层也自然还原到该旧形变。因为射影直线的 $H^1$ 为零，定理 17.2 说明这两个相对提升同构，且该同构还原正是先前选定的同构。由特殊纤维的标记开始逐步迭代，到 $j=4$ 得结论。

最后一步的核 $I=\mathfrak m^3$ 有基 $s^3,s^2t,st^2,t^3$；射影直线的全局导子有基 $\partial_x,x\partial_x,x^2\partial_x$。所求自同构群是这两个空间的张量积的加法群，即 $k^{12}$ 的加法群，而不是只有恒等。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**练习 18.1 解答。** 用 $g^0_{0\infty}=\operatorname{diag}(1,x^2)$ 共轭，$E_{12}$ 乘 $x^{-2}$，$E_{21}$ 乘 $x^2$；再用 $w=x^{-1}$ 得
$$
\operatorname{Ad}_{0\infty}(D_\infty)=x^{-3}E_{12}+x^2E_{21}.
$$
两项本来分别来自 $wE_{12}$ 和 $E_{21}$，确实都是 $w$ 图上的正则矩阵。一般 $w$ 图的 $(1,2)$ 元在交集上是 $x^{-2}k[x^{-1}]$ 中的函数，其指数都不超过 $-2$，因此不能给 $x^{-1}E_{12}$；另一个矩阵位置的项不会在对角共轭中混到这个位置。$x$ 图本身在这个位置只能给非负幂，所以两张图合起来仍缺少 $x^{-1}E_{12}$。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**练习 18.2 解答。** 自同态层的两个对角位置各是 $\mathcal O$，下三角位置是 $\mathcal O(a)$，上三角位置是 $\mathcal O(-a)$。前面三项没有一阶上同调；最后一项的 Laurent 商是 $k[x,x^{-1}]/(k[x]+x^{-a}k[x^{-1}])$，缺少的指数恰为 $-a+1,-a+2,\ldots,-1$，在 $a\ge2$ 时存在。故 $h^1=\max\{a-1,0\}$，基可取 $[x^{-j}E_{12}]$，$1\le j\le a-1$。全局截面则在每个位置取两个 Laurent 子空间的交；两个对角各一维，$\mathcal O(a)$ 有 $a+1$ 维，$\mathcal O(-a)$ 有 $\max\{1-a,0\}$ 维。因此
$$
h^0=2+(a+1)+\max\{1-a,0\}.
$$
特别 $a=0$ 时 $h^0=4$，符合常矩阵。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**练习 18.3 解答。** 过渡矩阵及其行列式为
$$
\begin{pmatrix}1&\varepsilon x\\ 0&x^2\end{pmatrix},
\qquad \det=x^2 .
$$
因为 $x^{-1}$ 在 $(1,2)$ 元的 Laurent 商中非零，过渡不是一个框架改动的边界，故丛不是其平凡提升。行列式过渡恰是旧过渡 $x^2$ 原样抬升；在指定旧框架下已经等于行列式丛的平凡提升。这也是迹零的一阶修正不改变行列式的例子。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**练习 18.4 解答。** 线丛的自同态局部是标量，而标量的共轭为恒等，所以 $\mathcal E nd(L)=\mathcal O_C$，无论 $L$ 的次数如何。第十六章中函数的 Laurent 计算直接给 $H^0(C,\mathcal O_C)=k$、$H^1(C,\mathcal O_C)=k\,[x^{-1}y]$，后一空间由该余类一维张成。因此一阶形变空间与相对自同构的加法群各是一份 $k$。具体可在两张图上先各自取 $L$ 的平凡底变换，再把交集上的原粘合映射乘以 $1+\varepsilon x^{-1}y$。即便 $L$ 未必在这两个仿射图上各自平凡，这个标量仍可乘原映射；若要写成矩阵，只需对覆盖细化。其自同态层余类非零，故得到非平凡形变。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**练习 18.5 解答。** 取 $P'=\mathbb Z$，并在 $P'/5P'=\mathbb Z/5\mathbb Z$ 指定基 $\bar2$。整数环可作为自由秩一模的基只有 $1,-1$，其剩余类分别为 $\bar1,\bar4$，都不是 $\bar2$。所以这个指定旧基无法抬升为自由基。若任取一个 $5$ 模下为二的整数 $t$，由 $1\mapsto t$ 得的映射模五是同构，却不是整模同构。证明中的余核 $C$ 即使满足 $C=5C$，也不能迭代得到 $C=0$：理想 $(5)$ 并不幂零。这个例子位于使用 Artin 幂零理想的假设之外，恰好说明该步骤不能略过。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**练习 19.1 解答。** 对每个 $n\ge2$，在该截断环中把横向过渡仍取为 $H=1+\varepsilon Ap$，反向用
$$
H^{-1}=\sum_{j=0}^{n-1}(-\varepsilon Ap)^j .
$$
几何级数相乘只余次数 $n$ 的零项。纵向过渡取恒等；两个指标都改变时，使用相应的横向过渡即可。每条路径的横向部分，往返时由 $HH^{-1}=1$ 抵消，而纵向不改变矩阵，所以过渡满足所有三重交相容条件。得到的丛在降低截断阶数时用同样的过渡，因而这些提升彼此相容。公式不使用任何阶乘倒数。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**练习 19.2 解答。** 令 $H_{01}=1+\varepsilon Ap$，$V_{01}=1+\varepsilon Bq$，反向取逆、不改变指标时取恒等。因 $AB=BA$，这两个矩阵在任一截断阶上严格交换（$p,q$ 是标量函数），所以它们各自的逆也交换。对图 $(i',j')$ 到 $(i,j)$ 定义过渡为 $H_{ii'}V_{jj'}$，在相应交集上限制函数。由于两个方向交换，三重交中的复合可分别计算横向与纵向的复合，每个方向只有两个指标，直接由逆与恒等给出所需过渡。于是构造了每一阶的丛，第一阶的两个方向正是给定的修正。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**练习 19.3 解答。** $A=E_{11}$，横向矩阵的行列式是 $1+\varepsilon p$；$B=E_{12}$，纵向矩阵的行列式是一。对这条行列式丛，可在三次截断底上仍用 $1+\varepsilon p$ 作横向过渡、用一作纵向过渡，反向取有限几何级数给出的逆。两个方向现在是标量，且纵向恒等，故精确满足拼接。原秩二丛的二阶偏差是 $(AB-BA)pq=E_{12}pq$ 这一类，非零但迹为零，行列式忽略了它，所以不存在矛盾。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**练习 19.4 解答。** 对 $i<j<\ell<t$，交错差分是
$$
\begin{aligned}
(\delta d)_{ij\ell t}
 &=b_{j\ell}b_{\ell t}-b_{i\ell}b_{\ell t}
      +b_{ij}b_{jt}-b_{ij}b_{j\ell}\\
 &=(b_{j\ell}-b_{i\ell})b_{\ell t}
      +b_{ij}(b_{jt}-b_{j\ell}).
\end{aligned}
$$
由三重交的 $b_{ij}+b_{j\ell}=b_{i\ell}$ 与 $b_{j\ell}+b_{\ell t}=b_{jt}$，右式恰为 $-b_{ij}b_{\ell t}+b_{ij}b_{\ell t}=0$。这里只在同一侧提出公因子，没有调换矩阵顺序；因此非交换矩阵代数中同样成立。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**练习 19.5 解答。** $p'=x^{-2}y$ 正是第十六章的无穷远图坐标 $z$，在 $U_1$ 上正则。第 $0$ 列两张图取换框架为恒等，第 $1$ 列两张取 $1+\varepsilon A z$。按 $a_i g_{ij}a_j^{-1}$ 的规则，横向过渡从 $1+\varepsilon A p'$ 变为恒等；纵向两端的换框架相同，且对 $1+\varepsilon Bq$ 的共轭在一阶没有影响，所以纵向过渡不变。新一阶数据只有纵向非平凡，于是将其直接提升到三次截断底，横向保持恒等，即可精确拼接。若要求还原到原框架而不只是同构类，可把上述框架变换本身也抬升到三次截断底再取逆，恢复原来的一阶过渡。由于 $p'$ 已来自一张图，$[p']=0$ 于 $Q_C$，所以原先无法消去的简单张量此时消失。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**练习 20.1 解答。** 用恒等呈示 $P=A$，$I=0$，所以 $T^1=0$。也可在给定扩张 $E\to A$ 中将每个 $x_j$ 任意抬成 $\widetilde x_j$，由多项式环的泛性质得到 $R$-代数截面；这给 $E\simeq A\ltimes M$。而 $T^0=\operatorname{Hom}_A(\bigoplus_j A\,dx_j,M)=M^n$。一个元 $(m_1,\ldots,m_n)$ 指定导子 $D(x_j)=m_j$，相应自同构将 $\widetilde x_j$ 换成 $\widetilde x_j+m_j$，并固定整个核。复合逐项相加。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**练习 20.2 解答。** $(x^2)/(x^4)$ 是自由秩一的 $A$-模，基为 $[x^2]$；对偶微分是 $A\xrightarrow{\times2x}A$。若特征不为二，核是 $kx$、余核是 $A/xA\simeq k$；余核类可取常数 $a$ 为代表。若特征为二，微分恒零，$T^0,T^1$ 都是 $A$，余核类可取 $a+bx$。对于所选代表 $c(x)$，扩张由
$$
k[\varepsilon,x]/(\varepsilon^2,\ x^2-\varepsilon c(x))
$$
给出，$\varepsilon$ 标记核单位。它模 $\varepsilon$ 后是 $A$，关系残值恰为 $c(x)$。改换 $x$ 的提升能改变的残值是 $2x$ 的倍数，故上述代表给出了各自特征下所有不同的类。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**练习 20.3 解答。** 第一套恒等呈示给 $[0\to A\,dt]$。第二套的核由单个首一关系 $y-x^2$ 生成，它在多项式环中不是零因子；故余法模是自由秩一，以 $[y-x^2]$ 为基。第二套复形是
$$
A\cdot[y-x^2]\longrightarrow A\,dx\oplus A\,dy,\qquad
[y-x^2]\longmapsto dy-2t\,dx,
$$
这里左端表示以该余法类张成的自由模。将右端基换成 $dx,dy-2t\,dx$，其行列式为一，所以可逆。微分在第二个分量为恒等，于是消去这一对，保留 $[0\to A\,dx]$，与第一套相同。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**练习 20.4 解答。** 以 $m$ 为核的生成元，在 (20.3) 中有 $x^2=y^2=0$、$xy=m$。核由原点评价给作用，所以也有 $xm=ym=m^2=0$；不过这些等式从前三式已推出。消去 $m$ 后，扩张等于 $k[x,y]/(x^2,y^2)$，基为 $1,x,y,xy$，核是 $k\,xy$。任何 $x,y$ 的提升只可能各加一个 $m$ 的标量倍数，而 $x,y,m$ 均乘 $m$ 为零，故提升的积始终为非零的 $m$。原代数中 $xy=0$，所以不存在代数截面，扩张不分裂。等价地，非零残值 $[xy]\mapsto1$ 也不在零微分的像中。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**练习 20.5 解答。** 纤维积 $E_{\lambda_1}\times_A E_{\lambda_2}$ 的核是 $M\oplus M$，乘法诱导的两个分量均由 $A$ 作用。加法的核 $\{(m,-m)\}$ 稳定于这个作用，又是平方零核内的子模，故为整个代数的理想。取商后，核经 $(m_1,m_2)\mapsto m_1+m_2$ 识别为 $M$。在纤维积中用两份多项式提升逐点配对，关系 $f\in I$ 的残值为 $(\lambda_1([f]),\lambda_2([f]))$；再取商，变为它们之和。由定理 20.1，这正对应 $T^1$ 中两类相加。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**练习 21.1 解答。** $B\simeq k[y]$，所以 $T^1(B/k;B)=0$。对相对关系 $g=y^3-t$，$J_x=-1$、$J_y=3y^2$。故连接映射将 $u$ 送到 $[-u]\in B/(3y^2)$。特征非三时，相对 $T^1=B/(y^2)$，能延伸恰当 $u$ 是 $y^2$ 的倍数，延伸下可取 $\delta(y)=u/(3y^2)$。特征三时，相对 $T^1=B$，连接映射为负恒等，只有 $u=0$ 能延伸；此时 $\delta(y)$ 可以是任意元素，因为方程的 $y$ 导数已为零。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**练习 21.2 解答。** 在 $B$ 中 $t=y^2$，旧关系导数为 $2y^2$，所以 $T^1(A/k;B)=B/(y^2)$。新相对导数为 $2y$，故 $T^1(B/A;B)=B/(y)$。底导子的取值 $u$ 必在 $\operatorname{ann}_B(2y^2)=(y^2)B$；连接映射给 $[-u]\bmod y=0$，因此相对 $T^1$ 可嵌入绝对 $T^1$。

用旧、新两条方程的对偶基 $e_f,e_g$，绝对余核要模掉 $2y^2e_f-e_g$ 和 $2ye_g$。先消去 $e_g=2y^2e_f$，再由 $2ye_g=0$ 得 $4y^3e_f=0$。故 $T^1(B/k;B)=B/(y^3)$，以 $e_f$ 为系数基。相对类 $[c]$ 先送到 $c e_g$，在此基下就是 $[2y^2c]\bmod y^3$。这个映射在 $B/(y)$ 上单射，像为 $(y^2)/(y^3)$；再往底的映射将系数取模 $y^2$，正好得到 $B/(y^2)$。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**练习 21.3 解答。** 两条旧、新关系取 $f=t^2$、$\widetilde g=y^2-t$。原 $x$ 方向（这里是 $t$ 方向）的微分为 $2t,-1$，相对的 $y$ 微分为 $2y$。替换后在 $B$ 中，第一方程不变，第二方程的 $t$ 导数增加 $(y+1)2t$，其 $y$ 导数增加 $t^2=0$。所以若原输出写成 $(a,b)$，新输出是 $(a,b+(y+1)a)$，可逆且其逆将加号改为减号。连接映射针对的是 $2t u=0$ 的底导子，故该剪切在这些输出上没有影响。相对余核中的连接类保持。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**练习 21.4 解答。** 在 $k[x]\to A$ 中余法基是 $[x^2]$，微分乘 $2x$；张量到 $B=k$ 后成为 $[k\xrightarrow0 k\,dx]$。用 $k[x]\to B$ 算绝对复形时，余法基是 $[x]$，所以为 $[k\xrightarrow{\mathrm{id}}k\,dx]$。相对 $A\to B$ 直接用零变量呈示；核 $(x)$ 自身平方零，故相对复形为 $[k\to0]$。第一箭头在次数 $-1$ 送 $[x^2]$ 到 $(x)/(x)^2$ 内的 $[x^2]=0$，不是单射。原因是第二层关系 $x$ 在 $A$ 中为零因子而非正则元素；不能把它和第一层的关系基当成两部分独立的余法基。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**练习 21.5 解答。** 商掉两个绝对关系可识别 $B=k[u,v]$。相对 $A$ 的 Jacobian 是 $\operatorname{diag}(2u,2v)$，所以 $T^1(B/A;B)=B/(u)\oplus B/(v)$。对底坐标 $s,t$ 的导数则给负恒等矩阵；因此连接类为 $(-a\bmod u,-b\bmod v)$。消失恰当 $a\in uB$ 且 $b\in vB$，这时分别指定 $\delta(u)=a/(2u)$、$\delta(v)=b/(2v)$ 可杀掉两条方程。因 $u,v$ 在 $B$ 都不是零因子、$2$ 是单位，两组取值唯一。两个障碍不能以一个商代替：例如 $(a,b)=(u,1)$ 时第一分量已为零，第二分量仍阻止延伸。

</div>

<div data-mb-solution="deformation-cotangent-fixed-lift-answer" data-mb-for="deformation-cotangent-fixed-lift">

**练习 21.6 解答。** 特殊纤维为 $A=k[x]/(x^2)$，$I=k t^2$，$M=A\otimes_k I$。完全交的余切复形是两项自由模 $[A\xrightarrow{2x}A]$，所以三个群依次为
$$
\operatorname{Ext}^0_A(L_{A/k},M)=(kx)\otimes_k I,\qquad
\operatorname{Ext}^1_A(L_{A/k},M)=(A/(x))\otimes_k I,\qquad
\operatorname{Ext}^2_A(L_{A/k},M)=0.
$$
设 $E_a=R'[X_a]/(X_a^2-t-a t^2)$。每个 $E_a$ 由首一二次方程呈示，故自由，且指定的还原同构将 $X_a$ 送到 $B$ 中的 $X$。任何保持还原的同构 $E_a\to E_b$ 必把 $X_a$ 送到 $X_b+t^2(c+d X_b)$，其中 $c,d\in k$。平方得到
$$
t+b t^2+2ct^2 X_b
$$
因为 $t^2 X_b^2=0$。由 $1,X_b$ 为自由基及 $2\ne0$，它等于 $t+a t^2$ 恰当 $b=a$ 且 $c=0$。此时每个 $d$ 都给出自同构，逆由 $-d$ 给出，复合对应系数相加。自同构群正是余切零次群在基 $x\otimes t^2$ 下的加法群。

</div>

<div data-mb-solution="deformation-cotangent-compatible-lift-answer" data-mb-for="deformation-cotangent-compatible-lift">

**练习 21.7 解答。** 单位仍为 $1$。对全在 $V$ 中的三元输入，结合子的线性项因 $V^2=0$ 和 $f_0(V,V)\subseteq V$ 而为零。二次项中的两个内层 $f_0$ 只能取到 $y$ 的倍数，而 $f_0(y,-)=f_0(-,y)=0$，故二次项也为零。两次合成线性于 $t$ 的乘法最多给出二次项，所以在任意 $k[t]/(t^r)$ 上都结合。对称性给交换性，底模 $A\otimes_k k[t]/(t^r)$ 自由，故平坦。各阶乘法都由同一个公式还原，因而相容。在原例用于排除提升的三元组 $(x,x,z)$ 上，现在 $f_0(f_0(x,x),z)=f_0(y,z)=0$，所以原来不能由 $x,z$ 方向修补的 $y$ 项消失了。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**练习 22.1 解答。** 将 $x$、$y$ 依次记为纤维积中的 $(x,0),(0,y)$。给定的两个取值使 $yD(x)+xD(y)$ 为零，因为乘积中的每一项都含 $xy$。因此幂级数环上的导子保持方程理想，给商环导子；两支分别是 $(x+x^2)\partial_x$ 与 $y^2\partial_y$，均在原点消失。若 $D(x)=1$、$D(y)=0$，同一关系的导数变为 $y$，在商环中非零，故不可能下降成导子。这不是正规化上任一局部向量场都能拼好的情形。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**练习 22.2 解答。** 选择新坐标的同一多项式作提升，得
$$
\widetilde X\widetilde Y=(2Y+Y^2)(3X+X^2)
=XY(2+Y)(3+X)=\varepsilon c(2+y)(3+x).
$$
常数项为 $6c$，其余属于 $(x,y)$，可由一阶坐标校正移走。现在第一支使用旧 $y$，切向基为 $\partial_{\widetilde x}=\frac12\partial_y$；另一支基为 $\partial_{\widetilde y}=\frac13\partial_x$。所以 $6c\,\partial_{\widetilde x}\otimes\partial_{\widetilde y}=c\,\partial_y\otimes\partial_x$，交换张量因子就回到原 $c\,\partial_x\otimes\partial_y$。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**练习 22.3 解答。** 正规化分量数 $m=1$、结点数 $\delta=1$、几何亏格 0，故 $g_a=1$。切层是正规化切线丛在两个前像消失后的下推，等于 $\mathcal O(2)(-p^+-p^-)\simeq\mathcal O(0)$ 的下推。由有限下推保上同调，$H^0$ 一维、$H^1$ 零。将两个前像移到 $0,\infty$，这条 1 维向量场就是 $x\partial_x$ 的倍数；它在无穷远参数 $u=1/x$ 中写成 $-u\partial_u$，确实在两端消失。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**练习 22.4 解答。** $m=2$、$\delta=3$，两个几何亏格均零，由 (22.5) 得 $g_a=2$。每个正规化分量有三个结点前像，所以切线丛要扣去三个点，变成 $\mathcal O(2-3)=\mathcal O(-1)$。射影直线上的 $\mathcal O(-1)$ 没有 $H^0$ 或 $H^1$（次数为负，且 Euler 示性数为零）。故切层的这两个群都为零；在无穷小层面没有自同构方向，不排除个别具体粘合仍有有限自同构。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**练习 22.5 解答。** 令 $x'=x+\varepsilon v$、$y'=y+\varepsilon u$。由于 $\varepsilon^2=0$，$x'y'=xy+\varepsilon(xu+yv)$，代换保留标记且有反代，方程成为 $x'y'=-\varepsilon c$。按 (22.1) 的符号约定，其平滑系数是 $-c$。若 $c=0$，已经得到平凡方程；若 $c\ne0$，任何带标记的坐标改动只在常数以外添 $(x,y)$ 项，不能消掉这份常数，故不与平凡形变同构。

</div>

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**练习 23.1 解答。** 归一化一个亏格零分量、两个结点，故 $g=0+2-1+1=2$。四个前像使切线丛降为 $\mathcal O(2-4)=\mathcal O(-2)$，其 $h^0=0,h^1=1$。所以 $\ker(\mathrm{loc})$ 一维，局部端是两个切线张量的直和，维数 2，总切空间维数 $1+2=3$。不能仅数两个结点而说总共两个自由度。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**练习 23.2 解答。** 每个正规化分量的 $(g_i,b_i)$ 是 $(1,1)$，稳定不等式左边为 1。分量切线丛的次数为零，扣去一处前像后变为次数 $-1$ 的线，故 $h^0=0$；亏格一的 Riemann–Roch 给 $h^1=1$。两份合计 2，这是保持局部结点类型的核；右边唯一平滑直线一维。总维数 3，也与 $g=1+1+1-2+1=2$ 及 $3g-3=3$ 符合。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**练习 23.3 解答。** 正规化有三个分量、六个结点，几何亏格均为零，所以 $g=0+6-3+1=4$。每个分量四个前像，扣去后成为 $\mathcal O(-2)$，故每份的 $h^1=1$，加起来第一项 $H^1$ 的维数为 3。右端 $\bigoplus_p S_p$ 有六份直线，维数 6；中间的整体切空间由正合性得维数 9。也可直接看每个分量的 $2g_i-2+b_i=2>0$，由稳定公式 $3\cdot4-3=9$ 核对。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**练习 23.4 解答。** 正规化切线丛在两个前像消失后为 $\mathcal O(0)$，所以 $H^0(C,\mathcal T_C)$ 一维、$H^1(C,\mathcal T_C)$ 零，算术亏格 1。无穷小自同构空间是一维，而 (23.2) 把整体切空间同构到唯一的 $S_p$，也为一维。$3g-3$ 在 $g=1$ 等于 0，但本例的 $2g_i-2+b_i=-2+2=0$，不满足稳定性；证明 (23.3) 时用于杀掉 $H^0$ 的负次数恰好失效，因此不能直接套用。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**练习 23.5 解答。** (23.2) 的满射说明任意指定参数对都有原像。若取一个实现，对它加上 $\ker(\mathrm{loc})$ 的任一类仍实现同一参数对；反过来同一原像纤维的两个类之差必在核中。练习 23.1 算出核一维，所以该纤维是仿射直线意义上的主齐性空间，没有由参数对给出的基点。对每个实现，先将双数底识别为 $k[t]/(t^2)$，再对映射 $k[t]/(t^{n+1})\to k[t]/(t^n)$ 逐层应用小扩张提升：核由 $t^n$ 张成并被极大理想杀掉。可从任意一阶类开始得到兼容的各阶提升，但这一步没有宣称提升唯一或已经代数化。

</div>

## 第二十四章

[返回章末习题](24_projective_line_extensions_and_a_splitting_jump.md#习题)

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**解。** $H^1(\mathcal O(-4))$ 的三项基是 $z^{-1},z^{-2},z^{-3}$。$1$ 在零图项 $\mathbb C[z]$ 中，$z^{-4}$ 在无穷图项 $z^{-4}\mathbb C[z^{-1}]$ 中，二者在商中都消失。剩余类为 $[z^{-3}+2z^{-1}]$，其在给出的基上的坐标是 $(2,0,1)$，不为零。因此该带标记的扩张不分裂。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**解。** 此时 $p-q=-1$。按正文的换基公式，取 $a_0(z)=z^2$、$a_\infty(w)=-1$ 得
$$
\lambda-a_0+z^{-1}a_\infty=z^2+z^{-1}-z^2-z^{-1}=0.
$$
故两张图的上三角幺换基将该过渡矩阵化为对角矩阵。对任意 Laurent 代表，非负幂可由零图消去，负幂全属于无穷图项 $z^{-1}\mathbb C[z^{-1}]$，所以 $H^1(\mathcal O(-1))=0$。这种扩张全部分裂，不是因为这一组参数恰好可处理。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**解。** 零图的商截面多项式是 $s_0=1$，故连接类为 $[\lambda s_0]=[z^{-1}]$。这是 $H^1(\mathcal O(-2))$ 的非零基元，连接映射从一维的 $H^0(\mathcal O)$ 到一维的 $H^1(\mathcal O(-2))$ 因此为同构。又 $H^0(\mathcal O(-2))=0$，所以 $H^0(E)$ 等于这个连接映射的核，结果为零。这里商丛有全局截面，但没有非零截面可以升入中间丛。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**解。** 扭转以后，端点是 $\mathcal O(-2)$ 和 $\mathcal O$，而 Hom 丛及 Laurent 类不变，仍是 $[t z^{-1}]$。相应的长正合列给出
$$
0\longrightarrow H^0(E_t(-1))\longrightarrow
 \mathbb C\xrightarrow{\ t\ }\mathbb C\longrightarrow H^1(E_t(-1))\longrightarrow0.
$$
中间箭头把 $1$ 送到 $[t z^{-1}]$，末端为零因 $H^1(\mathcal O)=0$。$t=0$ 时箭头为零，核和余核各一维；$t\ne0$ 时为同构，两者都为零。故 $h^0,h^1$ 都由这一条连接矩阵读出，而无需预先决定中间丛是哪两条线丛的直和。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**解。** 令 $c=t'/t$，$D=\operatorname{diag}(c,1)$。逐项相乘得
$$
D G_t=\begin{pmatrix}c z^{-1}&ct\\0&z\end{pmatrix}
=\begin{pmatrix}c z^{-1}&t'\\0&z\end{pmatrix}=G_{t'}D.
$$
因此在两图上同样取常数矩阵 $D$，就粘成中间丛的同构。它在商端是恒等，在子丛端却乘 $c$；若 $t\ne t'$，$c\ne1$，故它不是保持标记的同构。也不可能另有保持标记的同构，因为两个类 $[t z^{-1}]$ 与 $[t'z^{-1}]$ 在一维 Čech 商中确实不同。

</div>

## 第二十五章

[返回章末习题](25_rank_two_splitting_strata_by_cech_connecting_matrices.md#习题)

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**解。** $(1,0,1)$ 非零且其 $r=1$ 的矩阵是单位，故 $b=0$、丛为 $\mathcal O^2$。$(1,1,1)$ 非零，$r=2$ 的一列非零，但 $r=1$ 时两列相等且非零，有一维核，故 $b=1$、丛为 $\mathcal O(1)\oplus\mathcal O(-1)$。零参数的 $r=2$ 矩阵是零列，有非零核，且 $b$ 不能超过二，故 $b=2$、丛为 $\mathcal O(2)\oplus\mathcal O(-2)$。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**解。** 当 $\lambda=z^{-3}$，$r=1$ 的矩阵是
$$
C_{\lambda,1}=
\begin{pmatrix}0&0&1\\0&1&0\\1&0&0\end{pmatrix}.
$$
它可逆，故 $b=0$。当 $\lambda=z^{-1}$，在 $r=3$ 时唯一商基 $1$ 的像 $[z^{-1}]$ 非零，所以 $b$ 不可能是三。取 $r=2$ 时，商为 $\mathcal O(1)$，截面 $z$ 的连接类为 $[\lambda z]=[1]=0$ 因常数来自零图。它可提升为 $E_\lambda(-2)$ 的非零截面，故 $b=2$。对应的分裂型分别为平凡秩二丛以及 $\mathcal O(2)\oplus\mathcal O(-2)$。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**解。** 给定 $0\le r\le a$，把源基 $z^u$（$0\le u\le a-r$）乘以 $z^{-j}$，所得幂为 $z^{u-j}$。若 $u\ge j$，它是非负幂，从零图消掉；若 $j-u\ge a+r$，它从无穷图消掉。其余情况下 $1\le j-u\le a+r-1$，它就是靶空间的一个基元，且不同的 $u$ 给不同指数，故这些非零像线性无关。于是真正有核只可能且恰好在至少一个源基元的像为零时发生。

第一种消失可能当且仅当 $a-r\ge j$，因为源区间最大 $u$ 为 $a-r$；第二种可能当且仅当 $j\ge a+r$，因为最大 $j-u$ 对应 $u=0$。两者合起来等价于 $r\le |a-j|$。这个上界在 $1\le j\le2a-1$ 时属于 $[0,a-1]$，且确能取到，所以最大截面扭转 $b=|a-j|$。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**解。** 由例 25.2，$b=1$ 是非零参数满足 $c_1c_3-c_2^2=0$ 的情形；整体倍乘不改该方程，得到射影二次曲线。写
$$
[u:v]\longmapsto[u^2:uv:v^2].
$$
表达式随 $(u,v)$ 整体缩放只倍乘平方，所以给出良好定义的射影写法，且像满足方程。反过来，若 $c_1\ne0$，令 $[u:v]=[1:c_2/c_1]$，其像是 $[1:c_2/c_1:(c_2/c_1)^2]$，由方程恰等于原点。若 $c_1=0$，则 $c_2=0$ 且 $c_3\ne0$，对应 $[u:v]=[0:1]$。这是关于扩张参数的射影描述，不额外区别已经同构的中间丛。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**解。** 张量 $\mathcal O(-r)$ 后，分裂型是 $\mathcal O(b-r)\oplus\mathcal O(-b-r)$。由线丛截面公式，
$$
h^0(E_\lambda(-r))=\max(b-r+1,0)+\max(1-b-r,0).
$$
在 $a=2$、$r=0$ 时，$b=0,1$ 都给维数二，$b=2$ 给维数三。所以只看 $r=0$ 无法辨清均衡型与 $b=1$。再取 $r=1$，两个遗漏层的维数分别是零与一，便可区分；$b=2$ 时该扭转维数二，也与前两种不同。

</div>


## 第二十六章

[返回章末习题](26_grothendieck_splitting_and_rigidity_on_the_projective_line.md#习题)

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**解 26.1。** 最后一行、列给独立直和项 $\mathcal O(2)$。其余两项组成扩张 $0\to\mathcal O(-2)\to E'\to\mathcal O(4)\to0$，右上项为 $z^4\cdot z^{-1}$，故其 Laurent 类为 $z^{-1}$。扭转 $-4$ 后，商的常值截面经连接映射送到 $[z^{-1}]\ne0$ 于 $H^1(\mathcal O(-6))$，子丛也无截面，故 $H^0(E'(-4))=0$。更大的负扭转使两端同时无截面。扭转 $-3$ 时，商为 $\mathcal O(1)$，截面 $z$ 与 $z^{-1}$ 相乘得 $1$，在 Čech 商中为零，故它能提升。于是最高次数为 $3$。$E'$ 的行列式次数是 $-2+4=2$，另一次数必为 $-1$。整个 $E$ 分裂型为 $(3,2,-1)$，不同于原对角线的指数列。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**解 26.2。** 先按式 (26.2) 作一阶差分。从 $m=-2$ 到 $4$，$\#\{i:d_i\ge m\}$ 依次为 $4,4,3,3,3,1,1$。$N_E(5)=0$ 已排除所有 $d_i\ge5$，而秩为四及 $m=-2$ 处的差为四排除了更小次数。再对上述计数作差：恰为 $-1$ 的有一项，恰为 $2$ 的有两项，恰为 $4$ 的有一项。故排序分裂型为 $(4,2,2,-1)$，行列式丛次数为 $4+2+2-1=7$。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**解 26.3。** 每条从 $\mathcal O(e)$ 到 $\mathcal O(f)$ 的内部同态层为 $\mathcal O(f-e)$。将源次数 $3,1,-2$ 依次列为三行，目标次数 $2,0$ 依次列为两列，差值表为
$$
\begin{pmatrix}-1&-3\\1&-1\\4&2\end{pmatrix}.
$$
零次维数逐项为 $0,0,2,0,5,3$，和为 $10$。只有源次数 $3$、目标次数 $0$ 这个有序对给小于等于 $-2$ 的差，贡献 $h^1(\mathcal O(-3))=2$。其余五项均不贡献一次上同调，所以一次总维数是 $2$。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**解 26.4。** 三个对角项都是 $\mathcal O$，给零次维数 $3$。对每一对不同次数，从低次到高次的差分别为 $3,6,3$，给零次维数 $4,7,4$；高到低的三项没有零次，所以总为 $3+4+7+4=18$。后三项分别给一次维数 $2,5,2$，总为 $9$，其余一次为零。两仿射图及交集均仿射，所有二次为零。由第十八、十九章，$18$ 是一阶带标记自同构空间维数，$9$ 是第一阶带标记形变方向空间维数，$H^2=0$ 则使小扩张的障碍空间为零。障碍消失不等于这九个方向互相同构，也不等于没有自同构。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**解 26.5。** 写 $-7=5(-2)+3$。平衡型只能使用相差一的两个相邻次数，因此有三条 $\mathcal O(-1)$、两条 $\mathcal O(-2)$，即 $(-1,-1,-1,-2,-2)$。任意两次数差至多一，公式 (26.3) 给 $H^1(\mathcal E nd(E))=0$，于是推论 26.2 对每个带给定留数域的有限长度局部 Artin 底给出唯一的形变同构类：常值类。另一方面，$\mathrm{id}_E$ 是非零全局自同态，所以在双数上 $1+\varepsilon\,\mathrm{id}_E$ 是不等于恒等的一阶自同构，逆为 $1-\varepsilon\,\mathrm{id}_E$，且在特殊纤维上还原为恒等。这正好把形变类唯一和自同构平凡区分开来。

</div>

## 第二十七章

[返回章末习题](27_splitting_type_specialization_and_elementary_balancing.md#习题)

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**解 27.1。** $t=0$ 时过渡矩阵对角，分裂型为 $(5,-1)$。当 $t\ne0$ 时，两端为 $\mathcal O(-1),\mathcal O(5)$，且扩张代表为 $t z^{-1}$。在扭转 $-5$ 后的商截面 $1$ 被送到 $[t z^{-1}]\ne0$ 于 $H^1(\mathcal O(-6))$，子丛也没有截面，故 $H^0(E_t(-5))=0$。更高扭转时两端都没有截面。在扭转 $-4$ 后，商 $\mathcal O(1)$ 的截面 $z$ 乘 $t z^{-1}$ 得常数，故连接类为零、可提升。最高次数为 $4$，行列式次数仍为 $4$，其余次数为 $0$。所以一步把 $(5,-1)$ 变成 $(4,0)$，恰为命题 27.3。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**解 27.2。** 取扭转 $-5$，即 $m=4$。分裂型 $(5,1,-2)$ 给 $B(4)=1$，而 $(4,4,-4)$ 给 $B(4)=0$。再取扭转 $-1$，即 $m=0$，前者给 $5+1=6$，后者给 $4+4=8$。若前者为特殊型，第二个扭转违反命题 27.1 的截面不减少；若后者为特殊型，第一个扭转违反同一条件。故两方向均不可能。前缀和也验证：第一项 $5>4$，前两项和却为 $6<8$。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**解 27.3。** 张量分式域以后，两个挠项消失，故一般纤维的 $(h^0,h^1)$ 为 $(2,1)$。在式 (27.1) 中，$M^1[\varpi]$ 每个循环挠项各有一个留数域方向，分别由 $\varpi$ 与 $\varpi^4$ 的类生成，所以 $h^0(E_s)=2+2=4$（这里省略已固定的扭转）。$M^1/\varpi M^1$ 从自由项及两个循环挠项分别得到一维，故 $h^1(E_s)=3$。总长度 $2+5=7$ 记录解除挠项所需的幂次数，不是被单个 $\varpi$ 杀掉的方向数；纤维比较只取后者。两纤维的 Euler 特征都为 $1$。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**解 27.4。** 起始总和与目标总和均为 $4$，前缀和分别为 $(6,7,6,4)$ 和 $(3,5,5,4)$，故起始支配目标。算法给出
$$
(6,1,-1,-2)\longrightarrow(5,2,-1,-2)
\longrightarrow(4,2,0,-2)\longrightarrow(3,2,0,-1).
$$
第一步从 $(6,1)$ 到 $(5,2)$，第二步从 $(5,-1)$ 到 $(4,0)$，第三步从 $(4,-2)$ 到 $(3,-1)$。每步都是把较大次数减一、较小次数加一，差在移动前分别是 $5,6,6$，所以均满足命题 27.3 的条件。每次让未动的两条线丛常值直和，即给出所写左型为零纤维、右型为非零纤维的实际族。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**解 27.5。** 所求差为
$$
(a-m)_++(b-m)_+-(a-1-m)_+-(b+1-m)_+.
$$
第一项与第三项贡献 $1$ 当且仅当 $m<a$，其余为零；第二项与第四项贡献 $-1$ 当且仅当 $m\le b$，其余为零。因 $a\ge b+2$，合起来是
$$
h^0(E_s(-m-1))-h^0(E_\eta(-m-1))
=\begin{cases}1,&b<m<a,\\0,&\text{其他整数 }m.\end{cases}
$$
在两边各直和同一个向量丛后，相同扭转下相同的截面维数同时加到两边，故差不变。

</div>


## 第二十八章

[返回章末习题](28_embedded_first_order_deformations_and_normal_module.md#习题)

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

**解 28.1。** 商 $k[x,y]/I=k$，两个生成元构成正则序列，故法模是 $k^2$。给定 $(u,v)\in k^2$，理想是
$$
(x-a-\epsilon u,\ y-b-\epsilon v).
$$
代入坐标 $a+\epsilon u,b+\epsilon v$ 把商同构到 $D$，模 $\epsilon$ 与原标记一致。不同 $(u,v)$ 给不同的嵌入理想，因为坐标在商 $D$ 中的像不同；忘掉坐标之后，商代数看不见移动。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

**解 28.2。** 在 $D[x][y]$ 中关系 $y^2-\epsilon x$ 对 $y$ 首一，逐次除法给这个商以 $1,y$ 作 $D[x]$ 基，因而对 $D$ 自由。模 $\epsilon$ 为恒等的自同构只能把 $y$ 送到 $y+\epsilon h$，故作用于 $y^2$ 只产生 $y^2+2\epsilon yh$。对应切向量在 $k[x,y]/(y^2)$ 中是 $-2yh$，一定落在 $(y)$ 的像里；目标切向量却是 $x$ 的像，它模 $y$ 仍为 $x\ne 0$。两者不可能给同一理想。在特征 $2$，上述自同构方向甚至全部为零，结论仍成立。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

**解 28.3。** 若 $f x^d+g y=0$，令 $y=0$ 得 $f$ 可被 $y$ 整除，写作 $f=yh$；于是 $g=-x^dh$。因此唯一所需的关系由 $(y,-x^d)$ 生成，而这两个系数都在 $I$，在商中不限制像。$R/I$ 以 $1,x,\ldots,x^{d-1}$ 为基，故两个生成元的像可独立取两个次数小于 $d$ 的多项式 $p,q$，得维数 $2d$。相应理想为 $(x^d-\epsilon p,\ y-\epsilon q)$。消去 $y$ 后商就是 $D[x]/(x^d-\epsilon p)$，有对应的 $d$ 个自由基项，这也直接核对平坦性。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

**解 28.4。** 第一项若平坦，则不能杀死特殊纤维非零的 $y$；实际由 $x^2=\epsilon$ 与 $xy=0$ 却得到 $\epsilon y=x(xy)=0$，违反引理 28.1。第二项的切向量给 $x^2$ 的像为 $x$，其余为零，满足 $yx=0$ 与另一条零关系，所以定理 28.2 给平坦。关系中的二次项都可用 $1,x,y$ 的组合替换，故三者生成；它们模 $\epsilon$ 是基，由平坦判据的证明，这三项也正是一组自由基。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

**解 28.5。** 所有这样的自同构形如 $\operatorname{id}+\epsilon\partial$，因为展开乘积便是导子律，反之其逆为 $\operatorname{id}-\epsilon\partial$。写 $\partial(x),\partial(y)$ 的常数项为 $\lambda,\mu$。在 $R/(x,y)^2$ 中乘一个 $x$ 或 $y$ 会抹去它们的线性部分，所以得到的有序三元组为
$$
(-2\lambda x,\ -\lambda y-\mu x,\ -2\mu y).
$$
$\lambda,\mu$ 任取都由常系数导子实现。中间项为零已经迫使两个系数都为零；即使特征为 $2$，该子空间仍有维数 $2$。因此六维嵌入切空间对这个子空间的商有维数 $4$。这说的是固定特殊纤维、对模 $\epsilon$ 为恒等的环境变换取商，不是对所有坐标变换作全局分类。

</div>

## 第二十九章

[返回章末习题](29_three_point_hilbert_chart_and_commuting_multipliers.md#习题)

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

**解 29.1。** 代入式 (29.2) 得 $u_0=6$、$v_0=-14$、$w_0=-10$。对应理想为
$$
(x^2-6-2x-y,\ xy+14-3x-4y,\ y^2+10+2x-5y).
$$
取其中三项乘积的表达式 $U=6+2x+y$、$V=-14+3x+4y$、$W=-10-2x+5y$。先乘 $y$ 后乘 $x$ 时，$XY(x)=-14x+3U+4V=-38+4x+19y$。反过来 $YX(x)=6y+2V+W$，也等于 $-38+4x+19y$，与消元条件相符。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

**解 29.2。** 从平移后的三个关系写出
$$
x^2=-r^2+2rx,\qquad xy=-rs+sx+ry,\qquad y^2=-s^2+2sy.
$$
六项是 $(2r,0,s,r,0,2s)$，常数分别为 $-r^2,-rs,-s^2$。这些关系给的商确实有指定基：改用 $1,x-r,y-s$ 是可逆的三角换基，后二项的所有二次乘积都为零。矩阵迹为 $u_x+v_y=3r$ 以及 $v_x+w_y=3s$。若特征为 $3$，迹总为零，不随坐标改变；个别线性系数仍可读回 $r=v_y$、$s=v_x$。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

**解 29.3。** 在 $k[t]/(t^3)$ 里保留给定一阶关系，要求 $u_y,w_x$ 各形如 $t+\lambda t^2$，而 $v_x,v_y$ 都是 $t^2$ 的倍数。因此 $u_yw_x=t^2$、$v_xv_y=0$，式 (29.2) 强制 $v_0=t^2$，无论自由系数的二阶项怎么选。取 $u_y=w_x=t$、其余四项为零，系统给出的平坦理想即 $(x^2-ty,xy-t^2,y^2-tx)$；其商按命题 29.1 是自由秩三模。把 $xy$ 的常数项误写为零会破坏交换性。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

**解 29.4。** 在基 $1,x,x^2$ 下，$x^3$ 与 $y$ 都有唯一的次二坐标，因此给出所示的六个系数。反之，先由第二个关系消去 $y$，剩下一个首一三次多项式的商，确以 $1,x,x^2$ 为基；映到原商时三项的像是给定基，故显示的理想就是整个核。以旧基为坐标，三列 $1,x,y$ 构成上三角矩阵，最后一个对角元是 $b_2$，所以新基存在当且仅当 $b_2$ 可逆。此时
$$
x^2=-b_2^{-1}b_0-b_2^{-1}b_1x+b_2^{-1}y.
$$
若 $b_2$ 不是单位，即使 $y$ 与 $x$ 在某些纤维上不成线性倍数，也不能把三者当成整个底上的基。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

**解 29.5。** 三点的商满足 $x^2=x$、$xy=0$、$y^2=y$，故可先取生成理想 $(x^2-x,xy,y^2-y)$。在其商中，$x,y$ 是正交幂等元，$1-x-y$ 也幂等且与它们正交，三者和为 $1$。每个分别在一个点取值 $1$、另两个点取值 $0$，所以线性独立；又因所有高次项可降到 $1,x,y$，它们构成基并给商 $k^3$。求值映射无额外核，显示理想就是三点理想。若三点都在 $y=0$ 且横坐标互异，商同样是 $k^3$，但 $y$ 的像为零，不能以 $1,x,y$ 作基。此时对三个横坐标求值的 Vandermonde 矩阵行列式为横坐标差的乘积且非零，所以 $1,x,x^2$ 才给另一张图。

</div>

## 第三十章

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

**30.1** 当前图的理想为 $(y+2-3(x-1),(x-1)^2-4)$。取 $x-1=\pm2$，由第一式读出两点 $(3,4),(-1,-8)$。改成 $\delta_x=0$ 后，支持只剩中心 $(1,-2)$，但商为 $k[\varepsilon]/(\varepsilon^2)$，$x\mapsto1+\varepsilon$、$y\mapsto-2+3\varepsilon$。因此仍能读出方向 $k(1,3)$，不是原点处没有方向的单个约化点。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

**30.2** 在 $x$ 图令 $t=x-c_x$，则 $y-c_y=\lambda t$ 且 $t^2=\delta_x$。在 $y$ 图新基元为 $t'=y-c_y$，所以新方向是 $(\lambda^{-1},1)$、$\delta_y=\lambda^2\delta_x$。新线性生成元 $x-c_x-\lambda^{-1}(y-c_y)$ 是旧线性生成元的 $-\lambda^{-1}$ 倍；模此线性式，新二次式 $(y-c_y)^2-\delta_y$ 恰等于 $\lambda^2$ 乘旧二次式。因 $\lambda$ 是单位，两组生成元生成同一理想。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

**30.3** 映射为 $x_1\mapsto\varepsilon,x_2\mapsto2\varepsilon,x_3\mapsto-\varepsilon$。展开得 $f\mapsto f(0)+\varepsilon(\partial_1 f+2\partial_2 f-\partial_3 f)(0)$，所以在理想中恰要求常数和这一方向导数都为零。生成元可取 $x_2-2x_1,x_3+x_1,x_1^2$：前二式消去 $x_2,x_3$，后一式使剩下的环有基 $1,x_1$，恰同于 $k[\varepsilon]/(\varepsilon^2)$，故没有更大核。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

**30.4** 坐标环为 $k[u,x,y]/(y-2x,x^2-u)\cong k[u,T]/(T^2-u)$。首一二次方程给它一组 $k[u]$ 基 $1,T$，所以自由从而平坦。$u=0$ 时是中心零、方向 $(1,2)$ 的非约化二点；任一非零几何参数 $u$ 的代数闭值域上，$T^2-u$ 有两个不同根，给两点 $(\sqrt u,2\sqrt u)$ 与其相反点。平方根只用于描述该几何纤维，族自身的定义不依赖选取它。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

**30.5** 在基 $1,T$ 下，$m_1=I_2$ 给迹 $2=0$；$m_T$ 的两列都等于 $(0,1)^{\mathsf T}$，因为 $T^2=T$，所以迹为 $1$。于是无迹空间含标量线 $k1$，不能像本章那样与它成直和，且除以二本来也无意义。此例仍是实际存在的长度二商代数；它只否定这套迹归一化，不能否定特征二的 Hilbert 概形或其其他坐标构造。

</div>

## 第三十一章

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

**31.1** 记 $u=q_{11},w=q_{12},v=q_{22}$，唯一关系 $uv=w^2$。$uT\ne0$ 图以 $\delta=u,\lambda=w/u$ 作坐标，给 $(u,w,v)=(\delta,\delta\lambda,\delta\lambda^2)$；$vT\ne0$ 图以 $\delta'=v,\lambda'=w/v$ 作坐标，给 $(u,w,v)=(\delta'(\lambda')^2,\delta'\lambda',\delta')$。二者在 $\lambda$ 可逆处满足 $\lambda'=1/\lambda,\delta'=\lambda^2\delta$。例外纤维在两图分别是 $\delta=0$、$\delta'=0$ 的仿射直线，按 $\lambda'=1/\lambda$ 拼成 $\mathbb P^1$。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

**31.2** 中心 $c=(1,3)$，差的一半可取 $z=(-1,-2)$。故 $Q=\begin{pmatrix}1&2\\2&4\end{pmatrix}$。因 $q_{11}=1$ 可用第一图，$\delta_1=q_{11}=1,\lambda_2=q_{12}/q_{11}=2$。恢复的无序两点是 $c\pm(1,2)$，恰为题给两点。交换顺序只把 $z$ 换成 $-z$，所有 $z_i z_j$ 不变，所以这两项图坐标也不变。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

**31.3** 取行 $1,2$、列 $1,3$ 的二阶子式 $q_{11}q_{23}-q_{13}q_{12}=0$，先得 $q_{12}q_{13}q_{23}=q_{11}q_{23}^2$。再取行列均为 $2,3$ 的主二阶子式 $q_{22}q_{33}-q_{23}^2=0$，得到 $q_{11}q_{22}q_{33}$。这些替换在锥的坐标环内进行，没有除以任何可能为零的量。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

**31.4** 中心贡献四维；锥在顶点没有一次关系，独立的对称条目有 $4\cdot5/2=10$ 个。因此对称平方在对角点的切维数为 $14$，而概形维数是中心与锥维数之和 $4+4=8$。Hilbert 平方每个方向图是八维仿射空间，故其任一点切维数为八；固定对角点的纤维是 $\mathbb P^3$，维数为三。纤维维数不能用两个切维数相减得出。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

**31.5** 第一个图以 $\delta=0$ 刻画曲线，第二个图以 $\delta'=0$ 刻画，且 $\delta'=\lambda^2\delta$。沿曲线线性化，横向向量的两个局部系数也按 $\lambda^2$ 变换；方向线的标准基向量在重叠处按 $\lambda^{-1}$ 改变，因此这是 $\mathcal O_{\mathbb P^1}(-1)$ 的平方相应的纤维系数变换，法丛为 $\mathcal O_{\mathbb P^1}(-2)$。光滑曲面内的自交数是其法线丛的度，故为 $-2$。这里计算的是在中心固定的二维切片中一条曲线的自交。

</div>


## 第三十二章

[返回第三十二章](32_monomial_staircases_relations_and_grid_smoothings.md)

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

**解 32.1。** 固定 $x$ 指数分别为 $0,1,2,3$ 时，容许的 $y$ 指数从零到对应上界前一项，高度依次为 $5,3,3,1$；$x$ 指数至少四时没有格子。总长度 $5+3+3+1=12$。按题中生成元依次标为 $g_0,g_1,g_2,g_3$，三条关系为
$$
 xg_0-y^2g_1=0,\qquad x^2g_1-y^2g_2=0,\qquad xg_2-yg_3=0.
$$
它们分别在双次数 $(1,5),(3,3),(4,1)$，正是每对相邻生成元的最小公倍单项式处。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

**解 32.2。** 等比缩放将两个生成元分别乘 $t,t^2$，所以理想固定。商由 $y=-x,x^2=0$ 识别为 $\mathbb C[x]/(x^2)$，长度二。只缩放 $x$ 而保持 $y$，若因子取 $2$，则第一个生成元变为 $2x+y$，在原商中变成非零的 $x$，故新理想不等于原理想。32.1 节用的是可独立选两个缩放因子的整个环面；单个等比子群只能分离总次数，不能把同一次的 $x,y$ 拆开。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

**解 32.3。** 依 (32.3)，理想为 $(x(x-t),xy,y(y-t))$。三个点是 $(0,0),(t,0),(0,t)$。在 $1,x,y$ 上依次求值，矩阵为
$$
 \begin{pmatrix}1&0&0\\1&t&0\\1&0&t\end{pmatrix},
$$
其行列式为 $t^2$。因此非零纤维中的这三个元素独立，且由 $x^2=tx,xy=0,y^2=ty$ 张成，求值把商识别为 $\mathbb C^3$。零纤维的这三条关系正是 $x^2=xy=y^2=0$，保留三个基元但只在一个点支撑。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

**解 32.4。** 阶梯是 $(0,0),(0,1),(0,2),(1,0)$，故非零纤维为
$$
 (0,0),(0,t),(0,3t),(2t,0).
$$
参数方程为 $y(y-t)(y-3t)=0$、$xy=0$、$x(x-2t)=0$。中间的 $xy=0$ 对所有参数保持相同，因为产生第一个列坐标与第一个行坐标的 $\alpha_0,\beta_0$ 都取零。用三条方程可将任意单项式降至 $1,y,y^2,x$ 的组合；在非零纤维四个不同点求值独立，按定理 32.2 得自由秩四。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

**解 32.5。** 按题序记三个原基为 $e_0,e_1,e_2$。两条基本关系向量是 $x^2e_0-y^2e_1$ 和 $x^3e_1-y^2e_2$，双次数分别为 $(2,4)$ 与 $(5,2)$。故在 $(4,4)$ 只能达到第一条关系，为一维，基 $x^4e_0-x^2y^2e_1$。在 $(5,4)$ 两条都可达到，为二维，基为
$$
 x^5e_0-x^3y^2e_1,\qquad x^3y^2e_1-y^4e_2 .
$$
这里的两个相邻差分别连接三条可用的原生成元；它们线性独立且基元个数等于三减一。

</div>

## 第三十三章

[返回第三十三章](33_plane_hilbert_tangent_trace_duality_and_smoothness.md)

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

**解 33.1。** 因 $X=Y=0$，(33.2) 两个微分全部为零。$W$ 维数 $m^2$，故零、一次、二次同调维数正是 $m^2,2m^2,m^2$。当 $m>1$，一个向量在零算子下仅生成一维子模，$B$ 不是循环模，更不是 $R/I$ 的商表示。于是同时中心化子是整个 $W$ 而非维数 $m$ 的循环商；也没有当前理想的切空间识别。对 $m=1$，的确退化回原点理想的循环商。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

**解 33.2。** 唯一关系在两个生成元之间，以 $y^b,x^a$ 作系数；它们在商中都是零，所以两个生成元的像可在 $B$ 中完全独立选取。以 $H=(1+\cdots+u^{a-1})(1+\cdots+v^{b-1})$ 记商特征标，切空间为 $(u^{-a}+v^{-b})H$。由 $H^\vee=u^{1-a}v^{1-b}H$ 可算
$$
 (1-u^{-1})(1-v^{-1})H^\vee
 =1-u^{-a}-v^{-b}+u^{-a}v^{-b}.
$$
代入 (33.3) 后，$u^{-1}v^{-1}H^\vee=u^{-a}v^{-b}H$ 正好与最后一项抵消，得同一结果。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

**解 33.3。** 设三个像为 $b_0,b_1,b_2$，在 $B$ 中各写成常数 $c_i$ 加上 $x,y$ 线性项。第一条关系为 $xb_0=yb_1$，即 $c_0x=c_1y$，所以 $c_0=c_1=0$。第二条同理给 $c_2=0$。非恒定项都被再乘一个 $x$ 或 $y$ 杀掉，故没有别的限制。生成元依次有权 $v^2,uv,u^2$，目标 $x,y$ 的权是 $u,v$，所以所得六项依次为 $(uv^{-2},v^{-1})$、$(v^{-1},u^{-1})$、$(u^{-1},vu^{-2})$。求和给 $uv^{-2}+2v^{-1}+2u^{-1}+vu^{-2}$。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

**解 33.4。** 商有基 $1,x,y,y^2$。令 $b_0,b_1,b_2$ 分别为 $y^3,xy,x^2$ 的像。第一关系 $xb_0=y^2b_1$ 的左右分别只有 $b_0$ 的常数乘 $x$ 与 $b_1$ 的常数乘 $y^2$，故二常数为零。第二关系 $xb_1=yb_2$ 左边已为零，右边可能有 $b_2$ 的常数乘 $y$ 与其 $y$ 系数乘 $y^2$，故这两个系数也为零。于是允许的目标分别是 $(x,y,y^2),(x,y,y^2),(x,y^2)$，除以各生成元的权，求和得
$$
 uv^{-3}+v^{-2}+2v^{-1}+2u^{-1}+u^{-1}v+u^{-2}v^2.
$$
共有八维，是长度四的两倍，而不是由三个生成元每个四维得到的十二维。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

**解 33.5。** 在原理想添入 $xy=x^3-x(x^2-y)$、$y^2=x(xy)-y(x^2-y)$。以 $x^2-y,xy,y^2$ 为基候选，首项依次为 $x^2,xy,y^2$；两两的 $S$ 多项式分别为 $-y^2,-y^3,0$，都被 $y^2$ 约为零（这里按第一与第二、第一与第三、第二与第三排序）。故这是一组 Gröbner 基，标准单项式为 $1,x,y$。在参数族中，同一组 $S$ 多项式只将前两项改为 $-ty^2,-ty^3$，仍约为零，单项式 $1,x,y$ 张成。非零参数时 $y=t^{-1}x^2$、$xy=0$，商同构于 $\mathbb C[x]/(x^3)$；在函数域上 $1,x,y$ 独立，所以依无挠核论证在 $\mathbb C[t]$ 上就是自由基。$t=1$ 给原理想，$t=0$ 给 $(x^2,xy,y^2)$。

</div>

## 第三十四章

### 带框矩阵与平面有限点族

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

**解 34.1。** 所有算子是标量，循环子模就是 $R\xi$，等于 $R$ 当且仅当 $\xi$ 是单位。此时式 $\xi\eta=0$ 强制 $\eta=0$，换基用 $\xi^{-1}$ 把向量定成 $1$，而两个标量 $A,B$ 不变。商为 $\mathbb A^2$，在任意底上对应理想 $(x-A,y-B)$。在域上单位与非零等价，在环上则不能用非零代替可逆。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

**解 34.2。** $A=\left(\begin{smallmatrix}0&1\\0&0\end{smallmatrix}\right)$，$B=\left(\begin{smallmatrix}0&0\\0&1\end{smallmatrix}\right)$，所以 $AB=A$、$BA=0$。$\xi\eta=e_1(-e_2^*)=-A$，故方程成立。$\xi=e_1$ 被两个算子都杀掉，所有非空字词的作用为零，它只张成 $\langle e_1\rangle$。引理要求张成整个二维空间，所以并不矛盾。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

**解 34.3。** 以 $(\xi,A\xi)$ 为序，$A=\left(\begin{smallmatrix}0&b\\1&a\end{smallmatrix}\right)$。循环引理先给 $[A,B]=0$，所以 $B$ 与 $cA+dI$ 在 $\xi$ 上相等，在 $A\xi$ 上也相等，即 $B=cA+dI$。两个关系给理想 $(x^2-ax-b,y-cx-d)$；先消去 $y$ 再用首一二次式归约，商有自由基 $1,x$，故它正是核而无更多关系。反向任取 $a,b,c,d$ 都得一组合法乘法矩阵和循环向量，所以没有被遗忘的参数方程。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

**解 34.4。** 令 $C=(c_{ij})$，取其中复常系数部分即可。$\epsilon$ 的系数方程是
$$
       \begin{pmatrix}-c_{12}+p&q\\c_{11}-c_{22}&c_{12}\end{pmatrix}=0 .
$$
于是 $c_{12}=0,c_{11}=c_{22},p=q=0$，而 $c_{21}$ 自由。所以 $C=c_{11}I+c_{21}A$；没有非零的一阶余向量分支。由于 $(e_1,Ae_1)=(e_1,e_2)$ 在整个系数环上是一组基，这个计算正好检验了循环引理对含幂零底的一个实例。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

**解 34.5。** 把 $V$ 认作 $Q=\mathbb C[x,y]/I$ 且 $\xi=1$。若 $T$ 与乘 $x,y$ 交换，则对任意 $f$ 有 $T(f\cdot1)=f\cdot T(1)$；反之任何乘以 $u\in Q$ 的算子都有此性质。故中心化代数等同于 $Q$，维数 $n$。它的单位群是乘以可逆 $u$，固定 $1$ 只可能 $u=1$。对 $I=(x^2,y)$，中心化代数为 $\{\alpha I+\beta A:\alpha,\beta\in\mathbb C\}$，其中 $A^2=0$；无框时 $\alpha\ne0$ 即可逆，带框后只剩 $(\alpha,\beta)=(1,0)$。

</div>

## 第三十五章

### 矩阵辛约化与局部形式

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

**解 35.1。** 令无穷小换基为标量 $Z$，矩阵部分的方向是零，向量与余向量方向为 $(Z\xi,-\eta Z)$。与 $(p,q)$ 配对得 $qZ\xi+\eta Zp=Z(p\eta+\xi q)$，正好是 $Z\,\mathrm d(\xi\eta)$，没有额外负号。循环零簇可取截面 $\xi=1,\eta=0$，在该截面向量项消失，矩阵部分的两个标量坐标给 $\mathrm dA\wedge\mathrm dB$。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

**解 35.2。** 在 $(A,B,\xi,\eta)=(J,0,e_1,0)$，其中 $Je_1=e_2,Je_2=0$，线性约束为 $[J,b]+e_1q=0$。同第三十四章的计算，$q=0$ 且 $b$ 是 $I,J$ 的线性组合，而 $a,p$ 任意。零簇切空间为 $2+4+2=8$ 维。加上无穷小换基后，$p'=p+Ze_1$，故唯一要求 $Ze_1=-p$；又 $a'e_1=ae_1+Ze_2-JZe_1$，故唯一要求 $Ze_2=-ae_1-Jp$。这唯一决定 $Z$，满足所需归一；商空间只剩 $a'e_2$ 的两个坐标和 $b$ 的两个系数，共四维。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

**解 35.3。** 当 $c\ne0$ 时，$y=cx+d$ 允许改用 $\{1,y\}$，此时 $x=c' y+d'$，其中 $c'=c^{-1},d'=-d/c$。新的主矩阵是原 $B$ 的共轭，迹为 $a'=ca+2d$，常数参数为 $b'=-\det B=c^2b-cad-d^2$。若以主矩阵为 $y$、次矩阵为 $x$ 套用式 (35.4)，计算的是 $\operatorname{tr}(\mathrm dB\wedge\mathrm dA)$，等于原形式的负值。换基的变化项不影响已下沉的形式，由式 (35.3) 都落在式 (35.3) 的核里。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

**解 35.4。** 两个可拆的二形式各自平方为零，交叉项可交换，故
$$
           \omega^2/2
        =(a\,\mathrm da+\mathrm db)\wedge\mathrm dc
                           \wedge\mathrm da\wedge\mathrm dd
        =\mathrm da\wedge\mathrm db\wedge\mathrm dc\wedge\mathrm dd .
$$
含两份 $\mathrm da$ 的项为零，余项将 $\mathrm da$ 移到最前时跨过两个一次形式，不变号。这一顶次形式处处非零，包括 $a^2+4b=0$ 处；四维上二形式的顶外幂非零等价于非退化。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

**解 35.5。** 式 (35.1) 给 $X_F=(0,-I,0,0)$、$X_{G_0}=(I,0,0,0)$。两个方向都是加标量矩阵，保持交换子和循环性，且与换基相容，故其流和切向量都下沉到商。对任意零簇方向，配对等于相应函数的微分，所以它们下沉的方向仍是商上的 Hamilton 向量。代回式 (35.1) 得 $\omega(X_F,X_{G_0})=\operatorname{tr}I=n$。按题给符号约定为正；若只独立看每个点的平面坐标，这就是 $n$ 个等于一的贡献相加。

</div>

## 第三十六章习题解答

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

单行长 $n$ 时，格子坐标为 $(i,0)$，$0\le i<n$，臂长 $a=n-1-i$，腿长 $l=0$。由 (36.5)，每格贡献
$$
 t^{n-i},\qquad t^{-(n-1-i)}u.
$$
当 $i$ 从零遍历到 $n-1$，两组权分别为 $t^n,t^{n-1},\ldots,t$ 与 $u/t^{n-1},u/t^{n-2},\ldots,u$。所以完整特征是 $\sum_{k=1}^n t^k+u\sum_{k=0}^{n-1}t^{-k}$，正好有 $2n$ 条（计重数）。每组相应的两个权相乘为 $tu$，也与辛配对一致。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

三个格子为 $(0,0),(1,0),(0,1)$；第一格臂腿均为一，其余两格臂腿均为零。因此切特征为
$$
 t^2u^{-1}+t^{-1}u^2+2t+2u.
$$
另一方面 $W=1+t+u$，$W^*=1+t^{-1}+u^{-1}$，所以
$$
 WW^*=3+t+u+t^{-1}+u^{-1}+tu^{-1}+ut^{-1}.
$$
将这个乘积代入 $W^*+tuW-(1-t)(1-u)WW^*$，展开并合并相同 Laurent 单项式，所有其它项相消，剩下 $2t+2u+t^2/u+u^2/t$，与臂腿公式逐项相等。这里重复的 $t,u$ 各出现两次，表示对应权空间维数各为二。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

行长 $(2,2)$ 的四格坐标及臂腿权如下：
$$
 \begin{array}{c|c|c|c}
 s&a(s)&l(s)&\text{两权}\\\hline
 (0,0)&1&1&t^2/u,\ u^2/t\\
 (1,0)&0&1&t/u,\ u^2\\
 (0,1)&1&0&t^2,\ u/t\\
 (1,1)&0&0&t,\ u
 \end{array}
$$
因此八条权即为表中各对。逐对乘积均为 $tu$，全体权的乘积为 $(tu)^4$，并且每条权均不是恒等特征。代入 $t=u=1$ 得维数八，与长度四点 Hilbert 概形的光滑维数相符。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

旧杨图为 $(2)$，格子 $(0,0)$ 的臂为一、腿为零，权为 $(t^2,u/t)$；加入新格 $(0,1)$ 后它的腿变为一、臂不变，所以权改为 $(t^2/u,u^2/t)$。旧格 $(1,0)$ 不在改变的行或列中，继续贡献 $t+u$，新格 $(0,1)$ 的臂腿为零，也贡献 $t+u$。故变化量为
$$
 (t^2/u-t^2)+(u^2/t-u/t)+t+u.
$$
用 (36.6) 的 $W=1+t$、$W^*=1+t^{-1}$、$z=u$，得到
$$
 u^{-1}+tu^2-(1-t)(1-u)\bigl(u(1+t^{-1})+u^{-1}(1+t)+1\bigr).
$$
逐项展开整理，得到 $t^2/u-t^2+u^2/t-u/t+t+u$，恰为上述变化量。这是外角增加恒等式在三个格子情形的具体核对。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

对每格 $(a,l)$，两权 $t^{a+1}u^{-l}$ 与 $t^{-a}u^{l+1}$ 的乘积是 $tu$；共 $n$ 格，切表示全部权乘积即行列式特征 $(tu)^n$。第一条权的 $t$ 指数至少为一，第二条权的 $u$ 指数至少为一，所以无任何权等于恒等特征 $1$。环面表示按权空间直和分解，故其固定子空间恰为零权空间，这里必为零。

辛形式在几何环面缩放下整体乘 $tu$，所以其 $n$ 次外幂也整体乘 $(tu)^n$；非退化性说明最高外幂在每个切空间上非零。它在最高次切向量上的取值变换规律恰与切表示的行列式乘数一致，从而对行列式特征给出另一次核对。

</div>

## 第三十七章习题解答

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

对形状 $(3,2)$，各格臂长、腿长及钩长为
$$
 \begin{array}{c|c|c|c}
 s&a&l&h\\\hline
 (0,0)&2&1&4\\
 (1,0)&1&1&3\\
 (2,0)&0&0&1\\
 (0,1)&1&0&2\\
 (1,1)&0&0&1
 \end{array}
$$
反对角作用的全部整数权为 $\pm4,\pm3,\pm1,\pm2,\pm1$，共十条，正负各五条。用形式权参数 $\varepsilon$ 表示权乘积，则
$$
 (-1)^5(4\cdot3\cdot1\cdot2\cdot1)^2\varepsilon^{10}
 =-576\varepsilon^{10}.
$$
这个数值包含钩长一重复出现的全部重数。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

利用上一题的臂腿数据，代入 $A(a+1)-l$ 与 $-Aa+l+1$，得到
$$
 \begin{array}{c|c}
 s&\text{两整数权}\\\hline
 (0,0)&14,-8\\
 (1,0)&9,-3\\
 (2,0)&5,1\\
 (0,1)&10,-4\\
 (1,1)&5,1
 \end{array}
$$
共七个正权、三个负权。形状 $(3,2)$ 有五个格、两个非空行，所以 (37.6) 预测正权维数 $5+2=7$、负权维数 $5-2=3$，正与列表吻合。每格两权之和都为 $A+1=6$，也和辛形式的 $tu$ 缩放特征一致。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

由反对角固定理想的有限支撑结论，商 $V=\mathbb C[x,y]/I$ 支撑于原点，$\bar x\bar y$ 为幂零元。题设关系在商中化为
$$
 \bar x^3\bar y(1+2\bar x\bar y)=0.
$$
因为 $2\bar x\bar y$ 幂零，$1+2\bar x\bar y$ 是单位（其逆为有限交替几何级数）。乘逆得 $\bar x^3\bar y=0$，即 $x^3y\in I$；再乘 $xy$ 得 $x^4y^2\in I$。两个单项式在反对角权下都具有 $x$ 指数减 $y$ 指数等于二的相同权，所以按群作用作齐次分解时，它们仍在同一权分量内，不能单凭插值分开。这里必须使用局部有限商中的单位消去，才能分别推出两单项式属于理想。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

若 $4i+j=4i'+j'$ 且两组非负指数满足 $i+j<4,i'+j'<4$，则 $4(i-i')=j'-j$，右边绝对值至多三，所以 $i-i'$ 必为零，进一步 $j=j'$。因此截断空间中的权全部不同。不限制总次数时结论失效，例如 $(1,0)$ 与 $(0,4)$ 的权均为四。

对于长度四且支撑原点的有限代数商，极大理想的每一步非零幂必须严格下降（否则 Nakayama 引理使这个非零幂等于零），所以第四次幂为零，等价于原理想包含 $(x,y)^4$。由此只需在截断多项式环内识别理想的像；在该空间中互异权足以将不变子空间分解为单项式权线的直和。外部可能的权碰撞只发生于已被消去的高次数项，不妨碍这个结论。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

对每个杨图格子，钩长 $h=a+l+1\ge1$，所以反对角作用的两整数切权 $h,-h$ 均非零。一个一阶切方向属于固定子概形的切空间，当且仅当相应双数变形被所有群元素保持，等价于它属于原切表示的零权空间。这里零权空间为零，因此固定子概形在该点的切空间为零。若记固定子概形该闭点的局部环极大理想为 $\mathfrak m$，切空间为 $(\mathfrak m/\mathfrak m^2)^*$，故 $\mathfrak m/\mathfrak m^2=0$。局部有限型保证 $\mathfrak m$ 有限生成，Nakayama 引理给 $\mathfrak m=0$，局部环为剩余复数域，从而约化。

这只是固定点附近的一阶和局部固定概形的结论。正负切权可以告诉我们在该点处一阶收缩或膨胀方向，但全局吸引集还需要知道整条非线性轨道的收敛与覆盖情况，以及吸引集的概形结构。因此上述切空间判定本身不能证明吸引集是仿射胞腔或说明所有点的全局归宿。

</div>

## 第三十八章习题解答

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

Newton 恒等式分别给
$$
 \begin{aligned}
 p_1&=\operatorname{tr}A=-c_2,\\
 p_2&=\operatorname{tr}A^2=c_2^2-2c_1,\\
 p_3&=\operatorname{tr}A^3=-c_2^3+3c_2c_1-3c_0.
 \end{aligned}
$$
由这些多项式表达，$(p_1,p_2,p_3)\subseteq(c_2,c_1,c_0)$。反向先由 $c_2=-p_1$ 得 $c_2$ 属于迹理想；再由 $2c_1=c_2^2-p_2$ 得 $c_1$ 属于其中；最后 $3c_0=-c_2^3+3c_2c_1-p_3$ 也属该理想（复数上的二、三均可逆）。所以两理想完全相等，而不仅仅经取根基后相等。这说明三个纯 $x$ 迹条件在此开图中正好切出 $x^3=0$ 的系数条件。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

设 $x=cy+dy^2$（模 $y^3$）。代入 $y=ax+bx^2$，
$$
 y=ac\,y+(ad+bc^2)y^2\pmod{y^3}.
$$
故 $ac=1$、$ad+bc^2=0$，唯一解为 $c=a^{-1}$、$d=-b/a^3$。第二图的坐标表示因此是
$$
 x=\frac1a y-\frac b{a^3}y^2\pmod{y^3}.
$$
代回两个方向可验证复合确为恒等。第一图的斜率为 $a$，第二图为 $1/a$，在相交区域互为逆。二次系数则按 $-b/a^3$ 变换，不只是简单倒数或交换。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

直接展开 $p_{1,0}p_{0,1}$，其中相等指标的对角项是 $p_{1,1}$，所以
$$
 \sum_{i\ne j}x_i y_j=p_{1,0}p_{0,1}-p_{1,1}.
$$
对于三个指标，乘积 $p_{1,0}^2p_{0,1}$ 包含全部三元组。恰有两个指标相等的分划共有三种：若 $i=j\ne k$，贡献 $p_{2,0}p_{0,1}-p_{2,1}$；若 $i=k\ne j$ 或 $j=k\ne i$，两种各贡献 $p_{1,1}p_{1,0}-p_{2,1}$。三者全相等的贡献为 $p_{2,1}$。从全部乘积中去掉这些不相交的相等类型，得到
$$
 \sum_{i,j,k\ \text{两两不同}}x_i x_j y_k
 =p_{1,0}^2p_{0,1}-p_{2,0}p_{0,1}
     -2p_{1,1}p_{1,0}+2p_{2,1}.
$$
该推导也说明即使有两个指数对相同，对应的两种指标碰撞仍须分别计入。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

所给 $P$ 为首一 $n$ 次多项式，故商 $R[x,y]/(P(x),y)$ 在双数基环 $R$ 上自由秩 $n$，以 $1,x,\ldots,x^{n-1}$ 为基。模 $\epsilon$ 后 $P=X^n$ 且 $Q=0$，闭几何纤维是支撑原点的长度 $n$ 曲线型点。

但是 $P$ 的位置 $k$ 系数为 $\epsilon\ne0$，其所有更靠前的系数均为零。Newton 恒等式于是给较低的 $\operatorname{tr}(A^j)=0$（$j<k$），以及
$$
 P_{k,0}=\operatorname{tr}(A^k)=-k\epsilon\ne0.
$$
由于特征零，$k$ 是可逆标量。这违反了概形纤维方程 (38.4)，所以该双数族并没有经过原点纤维概形，尽管唯一闭几何纤维确实在其支撑集合内。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

在任一支撑原点的长度二局部代数中，极大理想维数为一，且平方为零（幂零性及维数已迫使如此）。因此余切空间维数一，所有闭点都曲线型。由 38.6，整个纤维的所有闭点都在 $U_x$ 或 $U_y$；这些为开图，在有限型的复数概形中若有非空闭补集一定含闭点，因此两个开图覆盖整个概形。根据 (38.7) 第一图为 $I=(x^2,y-qx)$，第二图为 $I=(y^2,x-py)$，各为仿射直线。交集恰 $q,p$ 可逆，且 $p=q^{-1}$，这就是 $\mathbb P^1$ 的标准图册粘接，得到概形纤维同构于 $\mathbb P^1$。

而长度三点 $I=(x,y)^2$ 的商以 $1,x,y$ 为基，极大理想二维且平方为零，余切空间也二维，不是曲线型。$1,x,x^2$ 与 $1,y,y^2$ 都不能作基，所以这个闭点不在任一曲线型开图中。

</div>

## 第三十九章习题解答

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

行长为 $(3,2)$，行落差依次为 $3-2=1$、$2-0=2$，故 $D_x=2$。列高为 $(2,2,1)$，列落差为 $0,1,1$，故 $D_y=1$。由 39.1 与 39.3，全部实际非零的迹微分为
$$
 \mathrm dP_{1,0},\quad \mathrm dP_{2,0},\quad \mathrm dP_{0,1}.
$$
它们各自出现在不同切权空间上，故线性无关，微分秩为三。图有五个格子，Hilbert 概形切维数十，因此原点纤维切维数为 $10-3=7$。这些非零微分已经覆盖所有可能的纯权类型，混合迹微分没有额外贡献。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

矩形的腿长零格子恰位于最下面的一行，其中臂长从 $a-1$ 向零严格递减，所以纯 $t^k$ 权对每个 $1\le k\le a$ 恰出现一次。类似地，臂长零的格子为最右一列，其腿长从 $b-1$ 到零，所以纯 $u^k$ 权对每个 $1\le k\le b$ 恰出现一次。其它格子所贡献的两种权不会变成纯正 $t$ 或纯正 $u$ 权。由 39.3，每个对应的纯迹微分非零，且不同权上的微分线性无关，所以总秩恰为 $a+b$。

在矩形中上述纯权没有发生重数大于一，但在一般杨图中同一纯权可以由不同阶梯落差的底部或右端格子分别贡献。纵使某个纯权空间为多维，对应给定幂和只有一个线性微分，至多贡献一维方程秩；全权重数并不是微分的秩。这也是使用最大落差而不是对所有正纯权重数求和的原因。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

行长 $(4,2,2)$ 的落差为 $(2,0,2)$，未变的 $F_0=X^2,F_1=1$，变动 $F_2=X^2+\epsilon$。由因子积公式，
$$
 P_0=X^2(X^2+\epsilon)=X^4+\epsilon X^2,\qquad
 P_1=P_2=X^2+\epsilon.
$$
对于 $F_2$，Newton 恒等式给 $s_1=0$、$s_2=-2\epsilon$，其余因子在正次数的幂和为零。三个 $P_j$ 均包含变动的 $F_2$ 恰一次，故
$$
 P_{2,0}=3(-2\epsilon)=-6\epsilon.
$$
因此这一形变方向在纯二次 $x$ 迹的微分下取非零值 $-6$，是第 39.3 节选取落差的一个明确实例。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

记 $V=\mathbb C[x,y]/(x,y)^2$，基为 $1,x,y$。一个 $R=\mathbb C[x,y]$ 模同态 $I\to V$ 由 $x^2,xy,y^2$ 的像 $U,V_1,W$ 决定，关系为 $yU=xV_1$、$yV_1=xW$（两条相邻最小公倍数关系生成全部关系；第三条跨越两端的关系由二者组合得到）。因为商中 $(x,y)^2=0$，设三个像的常数系数分别为 $u,v,w$，这两式变为 $uy=vx$、$vy=wx$。$x,y$ 独立，故 $u=v=w=0$。其余各个像的 $x,y$ 系数自由，共六个，因此 Hom 空间维数六，等于 Hilbert 概形切维数。

杨图为 $(2,1)$，行落差与列落差均为 $(1,1)$，所以最大落差都为一。迹方程微分中只有 $\mathrm dP_{1,0},\mathrm dP_{0,1}$ 非零且独立（例如分别向 $x,y$ 方向平移该长度三区域可得对应迹变化 $3\epsilon$）。故纤维切空间维数为 $6-2=4$。39.5 已证明整个长度三纤维的底层空间为二维曲线型开集的闭包，因此该点的局部 Krull 维数确为二。切维数四大于局部维数二，故点奇异；这里使用实际局部维数，而不是简单把切维数与某个其他开集维数作无根据的比较。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

行长 $(4,3,1)$ 的落差为 $(1,2,1)$。因此纯 $t^1$ 权重数为三（每个正落差贡献一个），纯 $t^2$ 权重数为一，其余纯正 $t$ 权不出现。列高为 $(3,2,2,1)$，落差为 $(1,0,1,1)$，所以纯 $u^1$ 权重数为三，纯 $u^k$（$k\ge2$）均不出现。最大落差为 $D_x=2,D_y=1$。

总共只有三个可能且实际非零的迹微分 $\mathrm dP_{1,0},\mathrm dP_{2,0},\mathrm dP_{0,1}$，每个作用于不同权空间，整体秩为三。图中格数 $n=4+3+1=8$，故原点纤维切维数 $16-3=13$。纯权重数合计为七，但每一个固定纯权只对应一个独立的迹函数，其微分是一个标量值线性形式；即使该权空间维数为三，该线性形式仍只能有秩一。因此相加权重数会夸大迹方程的秩。

</div>

## 第四十章习题解答

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

分拆 $(3,2,2,1)$ 的列高为 $(4,3,1)$，故
$$
 c(\lambda)=4^2+3^2+1^2=26.
$$
长度一、二、三的块数分别为 $1,2,1$，所以
$$
 C_A/J\cong\mathbb C\times M_2(\mathbb C)\times\mathbb C,
 \qquad\dim(C_A/J)=1+4+1=6.
$$
由 (40.6)，根基维数为 $26-6=20$。Jordan 块总数为四，故中心化幂零锥维数为 $26-4=22$。也可用线性分解核对：两个 $1\times1$ 矩阵代数的幂零锥维数为零，而 $M_2$ 的幂零锥维数为二，因此为 $20+2=22$。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

任意交换算子 $T$ 满足 $Te_1=TAe_0=ATe_0$。写 $Te_0=a e_0+b e_1+c f_0$，得 $Te_1=a e_1$；又 $ATf_0=TAf_0=0$，故 $Tf_0=d e_1+e f_0$。反向这些条件已保证在三个基向量上与 $A$ 交换，因此全部中心化矩阵为
$$
 T=\begin{pmatrix}a&0&0\\ b&a&d\\c&0&e\end{pmatrix},
 \qquad a,b,c,d,e\in\mathbb C.
$$
半单商映射取 $(a,e)$ 两个同长度常数项，故 $J$ 恰由 $a=e=0$ 的矩阵组成。任意 $J$ 中算子把 $e_0$ 送入 $\operatorname{span}(e_1,f_0)$，把 $f_0$ 送入 $\mathbb Ce_1$，把 $e_1$ 送零。于是任何两个 $J$ 中算子之积将全空间送入 $\mathbb Ce_1$，再乘任何一个 $J$ 中算子就为零，所以 $J^3=0$。这给出了本例小于一般统一界 $n^2=9$ 的实际幂零界。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

对单个长度 $n$ 的 Jordan 链，可把空间识别为 $\mathbb C[z]/(z^n)$，$A$ 对应乘 $z$。任何与 $A$ 交换的线性算子是关于 $\mathbb C[z]$ 的模同态，且完全由 $1$ 的像决定；取任意 $u$ 作为其像，唯一对应的模同态就是乘以 $u$。按复合计算得到与多项式商乘法一致的代数同构。若 $u$ 的常数项为零，则 $u$ 被 $z$ 整除，$u^n=0$，其乘法算子幂零。若常数项非零，$u$ 是单位（归一化后使用有限几何级数），其乘法算子为可逆元，不能幂零。因此幂零锥正是理想 $(z)/(z^n)$，作为线性空间维数为 $n-1$，这也吻合 $c(\lambda)-\ell=n-1$。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

$A=0$ 时所有 $n$ 阶矩阵都与 $A$ 交换，$C_A=M_n(\mathbb C)$。此时只有长度一的 Jordan 块，个数 $m_1=n$，半单商映射为恒等。所以半单商为 $M_n(\mathbb C)$，核及 Jacobson 根基为零。

对于三阶矩阵，取族
$$
 J_t=\begin{pmatrix}
 0&1&0\\0&0&t\\0&0&0
 \end{pmatrix}.
$$
它始终严格上三角，所以幂零。$t\ne0$ 时 $J_t^2$ 非零，幂零指数为三，故为长度三的单 Jordan 块；$t=0$ 时秩为一且平方为零，恰具有 $(2,1)$ 型。它直接展示了这个较小 Jordan 型的点位于单块轨道闭包内。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

同长度的循环块有 $s$ 个，故
$$
 C_A=M_s(\mathbb C[z]/(z^d)),\qquad
 J=z M_s(\mathbb C[z]/(z^d)),\qquad C_A/J=M_s(\mathbb C).
$$
所以 $\dim C_A=ds^2$、$\dim J=(d-1)s^2$。半单商中的幂零锥维数为 $s^2-s$，因此 $\dim\mathcal N(C_A)=ds^2-s$。每个 $J$ 中元素含有一个中心因子 $z$，故 $J^d=0$；若 $d>1$，$zI_s\in J$ 且 $(zI_s)^{d-1}\ne0$，所以最小正幂零指数恰为 $d$。若 $d=1$，$J=0$，按题设约定指数一，仍等于 $d$。

</div>

## 第四十一章习题解答

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

长度四的分拆及块数有 $(4)$ 一块，$(3,1)$ 与 $(2,2)$ 两块，$(2,1,1)$ 三块，$(1,1,1,1)$ 四块。因此按 (41.5)，三维层只有 $(4)$；二维层为 $(3,1),(2,2)$；一维层为 $(2,1,1)$；零维层为 $(1,1,1,1)$。全局维数为最大层维数三，唯一达到者为 $(4)$，其闭包给唯一最高维分量。零维层对应乘 $x$ 的算子为零，即 $x\in I$；剩余商为由 $y$ 生成的长度四支撑原点的商，其唯一可能是 $\mathbb C[y]/(y^4)$，因此理想恰为 $(x,y^4)$。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

理想 $(x^2,y^2)$ 的商基为 $1,x,y,xy$。乘 $x$ 有两条长度二的链 $1\mapsto x\mapsto0$ 与 $y\mapsto xy\mapsto0$，所以 Jordan 型为 $(2,2)$、块数二。该 Jordan 层维数为 $4-2=2$，而整个原点纤维的维数为 $4-1=3$。

该杨图为二乘二矩形，最大行列落差均为二，因此
$$
 \dim T_IX_0=2\cdot4-2-2=4.
$$
局部 Krull 维数不超过全局维数三，而切维数为四，故这一几何点不光滑。在判定中，无论它实际位于多少个局部分量上，使用全局维数上界都足够。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

行长为 $(3,1,1)$，行落差为 $2,0,1$，列高也是 $(3,1,1)$，列落差为 $2,0,1$。所以 $D_x=D_y=2$，长度 $n=5$，由 (39.6) 得
$$
 \dim T_{I_\lambda}X_0=10-2-2=6.
$$
全纤维维数由 (41.6) 为四。点的局部维数不超过四，但其 Zariski 切空间六维，故必为奇点。这也给出了本例钩形杨图既非单行也非单列的奇异性。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

对 $(2,1)$，块数为二，中心化代数维数
$c(\lambda)=2^2+1^2=5$（列高为二、一）。幂零中心化空间维数为 $c-\ell=5-2=3$。固定第一矩阵后，加上循环向量并取循环开条件不改变维数，所以得 $3+3=6$ 维的不可约开集。第一矩阵的共轭轨道维数为 $n^2-c=9-5=4$。由 (41.3) 的纤维计算，带框层维数为 $4+6=10$。再除去 $\mathrm{GL}_3$ 的九维框架丛纤维，得到最终底层维数 $10-9=1$，恰等于 $n-\ell=3-2=1$。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

将各不可约局部闭层记为 $S_1,\ldots,S_k$，唯一最大维数的层设为 $S_1$。每个 $\overline{S_i}$ 都不可约且维数与该层相等，这些闭包覆盖整个空间。令 $D=\dim S_1$，则全空间维数为 $D$。任取一个 $D$ 维不可约分量 $C$；因为 $C$ 被有限个闭集合 $C\cap\overline{S_i}$ 覆盖，至少一个必等于 $C$（否则违反不可约性）。其所在层闭包需要有至少 $D$ 的维数，故必为 $\overline{S_1}$。既然 $\overline{S_1}$ 不可约，而 $C$ 为极大不可约闭子集，得 $C=\overline{S_1}$。又 $\overline{S_1}$ 自身具有维数 $D$，一定包含于某一个 $D$ 维分量，因此它就是唯一最高维分量。

例如在 $\mathbb A^3$ 中取平面 $z=0$ 与孤立点 $(0,0,1)$ 的并。这两个集合都是闭的不可约分量，平面为唯一二维分量，孤立点为零维分量；整体显然可约。因此仅由层维数严格最大的唯一性，不能排除所有较低维层的闭包形成额外分量。要证明整个原点纤维不可约，还必须证明所有层均位于同一最高维分量中。

</div>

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

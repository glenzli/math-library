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

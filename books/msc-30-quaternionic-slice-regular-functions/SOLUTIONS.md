# 习题解答

## 第一章　复平面怎样在四元数球内拼起来

<div data-mb-solution="slice-01-matrix-inverse-answer" data-mb-for="slice-01-matrix-inverse">

**1.1** 复坐标为 $a=1+i$、$b=2$，故

$$
M(q)=\begin{pmatrix}1+i&2\\-2&1-i\end{pmatrix},\qquad
\det M(q)=(1+i)(1-i)+4=6.
$$

因此 $q^{-1}=(1-\mathbf i-2\mathbf j)/6$。令 $u=\mathbf i+2\mathbf j$，则 $u^2=\mathbf i^2+2(\mathbf i\mathbf j+\mathbf j\mathbf i)+4\mathbf j^2=-5$，从而 $(1+u)(1-u)=(1-u)(1+u)=1-u^2=6$。左右乘上所求逆元都给出单位。

</div>

<div data-mb-solution="slice-01-left-and-right-answer" data-mb-for="slice-01-left-and-right">

**1.2** 在任意 $I$ 切片，$qa=(x+Iy)a$ 的两份偏导为 $a$ 与 $Ia$，切片方程左端为 $a+I^2a=0$。对 $(x,y)\mapsto a(x+Iy)$，两份偏导为 $a$ 与 $aI$，方程左端为 $a+IaI$。它为零等价于 $Ia=aI$。若 $a=x+y\mathbf i+z\mathbf j+w\mathbf k$ 与 $\mathbf i$ 可交换，展开 $\mathbf i a-a\mathbf i=2z\mathbf k-2w\mathbf j$ 得 $z=w=0$。进一步与 $\mathbf j$ 可交换便要求 $y=0$。故左放的常系数 $a$ 必为实数。任意实数与每个 $I$ 可交换，故反向也成立。

</div>

<div data-mb-solution="slice-01-splitting-and-reconstruction-answer" data-mb-for="slice-01-splitting-and-reconstruction">

**1.3** 由于 $\mathbf k=\mathbf i\mathbf j$，在 $\mathbb C_{\mathbf i}$ 上有 $f(z)=z^3+(z+\mathbf i)\mathbf j$。于是 $f(\mathbf i)=-\mathbf i+2\mathbf k$，$f(-\mathbf i)=\mathbf i$。用推论 1.2 证明中的记号，

$$
A=\tfrac12(f(\mathbf i)+f(-\mathbf i))=\mathbf k,
\qquad B=-\tfrac12\mathbf i(f(\mathbf i)-f(-\mathbf i))=-1+\mathbf j.
$$

所以 $f(\mathbf j)=A+\mathbf j B=\mathbf k-\mathbf j-1$。直接代入也有 $\mathbf j^3+\mathbf j^2+\mathbf k=-\mathbf j-1+\mathbf k$。

</div>

<div data-mb-solution="slice-01-geometric-series-answer" data-mb-for="slice-01-geometric-series">

**1.4** 各项范数等于 $|q|^n$，故在 $|q|<1$ 时绝对收敛，在 $|q|\ge1$ 时通项不趋于零。由有限和恒等式 $(1-q)\sum_{n=0}^N q^n=1-q^{N+1}$，在开球内取极限后右乘 $\mathbf j$，得和为 $(1-q)^{-1}\mathbf j$。在固定切片，$\partial_x$ 可以逐项作用，因而

$$
\partial_x\sum_{n\ge0}q^n\mathbf j=\left(\sum_{n\ge1}nq^{n-1}\right)\mathbf j=(1-q)^{-2}\mathbf j.
$$

最后一步在 $\mathbb C_I$ 内对普通几何级数求导，右侧系数 $\mathbf j$ 保持原位。

</div>

<div data-mb-solution="slice-01-extension-from-real-answer" data-mb-for="slice-01-extension-from-real">

**1.5** 用实轴上的 Taylor 系数定义

$$
f(q)=\sum_{n\ge0}\frac{(-1)^nq^{2n}}{(2n)!}
+\left(\sum_{n\ge0}\frac{(-1)^n q^{2n+1}}{(2n+1)!}\right)\mathbf j.
$$

两份级数在每个有限球上绝对收敛，定理 1.1 给出整个 $\mathbb H$ 上的左切片正则性及实轴延拓的唯一性。若 $I$ 是虚单位，代入 $q=I$ 后两份和分别为 $\cosh 1$ 和 $I\sinh 1$。因此

$$
f(\mathbf i)=\cosh 1+\mathbf k\sinh 1,
\qquad f(\mathbf j)=\cosh 1-\sinh 1=e^{-1}.
$$

</div>

## 第二章　乘法换一种顺序，零点会走到哪里

<div data-mb-solution="slice-02-constant-factor-answer" data-mb-for="slice-02-constant-factor">

**2.1** 系数卷积给出 $(f\star g)(q)=q\mathbf i-\mathbf i\mathbf j=q\mathbf i-\mathbf k$。其唯一零点是 $q=\mathbf k\mathbf i^{-1}=-\mathbf j$。逐点积则为 $\mathbf i(q-\mathbf j)$，唯一零点是 $\mathbf j$。由求值公式，正则乘积消失等价于 $\mathbf i^{-1}q\mathbf i=\mathbf j$。这给出 $q=\mathbf i\mathbf j\mathbf i^{-1}=-\mathbf j$，与系数计算一致。

</div>

<div data-mb-solution="slice-02-shifted-zero-answer" data-mb-for="slice-02-shifted-zero">

**2.2** $q=\mathbf i$ 处第一因子为零，所以乘积为零。若 $q\ne\mathbf i$ 而乘积为零，则 $f(q)^{-1}qf(q)=2\mathbf j$。共轭保留实部和虚部长度，所以 $q=2I$，其中 $I\in\mathbb S$。由系数卷积，

$$
(f\star g)(q)=q^2-q(\mathbf i+2\mathbf j)+2\mathbf k.
$$

在 $q=2I$ 时，$A=-4+2\mathbf k$、$B=-2\mathbf i-4\mathbf j$。因 $B^{-1}=(2\mathbf i+4\mathbf j)/20$，解 $A+IB=0$ 得

$$
I=-AB^{-1}=\frac{4\mathbf i+3\mathbf j}{5}.
$$

它是长度一的纯虚四元数，所以相应零点确实存在。全部零点为 $\mathbf i$ 和 $(8\mathbf i+6\mathbf j)/5$。

</div>

<div data-mb-solution="slice-02-quadratic-and-extra-factor-answer" data-mb-for="slice-02-quadratic-and-extra-factor">

**2.3** 前两个因子的卷积为 $\Delta_a(q)$。它有实系数，因此作为左因子时正则乘法等于逐点乘法，$h(q)=\Delta_a(q)(q-b)$。四元数的每个非零元素都可逆，故两个因子的逐点积为零当且仅当其中之一为零。于是 $h$ 的零点集恰为 $[a]\cup\{b\}$。若 $b\in[a]$，后因子未增加新的零点，集合就是 $[a]$。若 $b\notin[a]$，则球面外另有一点 $b$。

</div>

<div data-mb-solution="slice-02-cosh-division-answer" data-mb-for="slice-02-cosh-division">

**2.4** 在每个 $\mathbb C_I$ 上，级数是普通复函数 $\cosh z$ 的同构像。从 $(I\pi/2)^{2n}=(-1)^n(\pi/2)^{2n}$ 得 $f(I\pi/2)=\cos(\pi/2)=0$。因此 $f=\Delta_a\star h$，其中 $a=I\pi/2$，而 $\Delta_a(q)=q^2+(\pi/2)^2$。实系数保证该乘积可逐点计算。在所选切片沿实坐标求导，于 $a$ 处有

$$
\partial_x f(a)=2a\,h(a)+\Delta_a(a)\partial_x h(a)=I\pi h(a).
$$

另一方面该切片的导数为 $\sinh a=I\sin(\pi/2)=I$，这个等式也可对给定级数逐项求导得到。左乘 $(I\pi)^{-1}$，所以 $h(I\pi/2)=1/\pi$ 对每个 $I\in\mathbb S$ 成立。

</div>

<div data-mb-solution="slice-02-star-inverse-answer" data-mb-for="slice-02-star-inverse">

**2.5** 对 $n\ge1$，$u\star v$ 的第 $n$ 个系数为 $\mathbf i^n-\mathbf i\mathbf i^{n-1}=0$，$v\star u$ 的第 $n$ 个系数为 $\mathbf i^n-\mathbf i^{n-1}\mathbf i=0$。两者常数项为一，故均等于常函数 $1$。

令 $q=\mathbf j/2$，则偶数项 $q^{2m}\mathbf i^{2m}$ 为 $4^{-m}$，奇数项 $q^{2m+1}\mathbf i^{2m+1}$ 为 $4^{-m}q\mathbf i$。因此 $v(q)=\frac43(1+q\mathbf i)=\frac43(1-\mathbf k/2)$，$u(q)=1+\mathbf k/2$。逐点乘积为 $\frac43(1-\mathbf k^2/4)=5/3$。

</div>

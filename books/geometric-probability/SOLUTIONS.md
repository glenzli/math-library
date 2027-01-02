# 习题解答

这里保留与正文相同的编号和取样口径。

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 题解。** 对命中大圆盘的直线归一化抽样，得到 $t\sim\mathrm{Unif}[-R,R]$。命中同心小圆盘的事件为 $|t|\le r$，概率 $2r/(2R)=r/R$，$r=0$ 时亦为零。对固定方向，命中事件由一维偏移决定，而非二维面积点抽样，故一般不等于面积比 $r^2/R^2$；仅在 $r=0$ 或 $r=R$ 时二者相等。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 题解。** $q=2$、$\alpha_0=\pi/6$、$\cos\alpha_0=\sqrt3/2$，所以命中概率为
$$
\frac{2}{\pi}\left[2-\sqrt3+\frac{\pi}{3}\right]
=\frac23+\frac{4-2\sqrt3}{\pi}.
$$
交点数期望为 $4/\pi>1$，而命中概率小于一，因为夹角充分接近零时未命中的条件概率为正。交点数计入全部相交格线，其期望可以大于一。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 题解。** 固定法向角，线段的投影为一个长度为 $L|u_\theta\cdot v|$ 的子区间，$v$ 是其单位方向；它在 $[-R,R]$ 内。对法向角积分，命中测度为 $L\int_0^\pi|\cos\theta|\,d\theta=2L$（由旋转不变性可化为轴向线段），分母为 $2\pi R$，得 $L/(\pi R)$。在轴向情形，命中直线的法向角测度微元是 $L|\cos\theta|\,d\theta$；除以 $2L$ 得条件密度 $|\cos\theta|/2$，故条件角分布并不均匀。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 题解。** 法向投影长度为 $3d/2$，一个完整格距几乎必然包含一个交点，剩余长度 $d/2$ 以概率 $1/2$ 包含额外一个交点。故 $N=1,2$ 各以概率二分之一出现，期望为 $3/2$，而命中概率是一。长投影情形下不能把 $N$ 当成命中事件的指示变量；本题夹角固定，亦不应再对夹角分布积分。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 题解。** 恒平行时 $\alpha=0$，投影长度为零，命中概率为零。恒垂直、$L=d/2$ 时，最近线距中心不超过 $d/4$ 的概率为 $1/2$，所以命中概率为二分之一。若针长仍为 $d/2$ 却改为夹角均匀分布，$(2/\pi)(1/2)=1/\pi$。因此即使几何尺寸固定，抽样分布仍影响命中概率。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 题解。** 端点模型下 $\Delta$ 均匀分布，期望为 $2R\int_0^\pi\sin(\Delta/2)\,d\Delta/\pi=4R/\pi$。直线模型下 $D$ 均匀分布，期望为 $R^{-1}\int_0^R 2\sqrt{R^2-d^2}\,dd=\pi R/2$。中点模型中 $D$ 的密度为 $2d/R^2$，期望为 $(4/R^2)\int_0^R d\sqrt{R^2-d^2}\,dd=4R/3$。中点模型的期望大于端点模型，但弦长超过 $\sqrt3 R$ 的概率却更小；单个阈值的尾概率并不足以确定弦长期望。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 题解。** 令 $v=d/R$。三种 $D$ 的分布函数分别为 $(2/\pi)\arcsin v,\ v,\ v^2$。后者 $v^2\le v$；$\arcsin v$ 在区间 $[0,1]$ 凸，所以图像位于连接 $(0,0),(1,\pi/2)$ 的弦的下方，得到 $(2/\pi)\arcsin v\le v$。另外，$v=1/2$ 时端点法 $1/3>1/4$，$v=\sqrt3/2$ 时端点法 $2/3<3/4$，可见端点模型与中点模型的分布函数交叉。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 题解。** 直接按直线抽样时，$D\sim\mathrm{Unif}[0,R]$，故 $\mathbb E_{\mu}L^2=4(R^2-R^2/3)=8R^2/3$。面积点模型相对于直接直线模型的密度正比于 $L$，故其期望为 $\mathbb E_{\rm pt}L=\mathbb E_{\mu}L^2/\mathbb E_{\mu}L=(8R^2/3)/(\pi R/2)=16R/(3\pi)$。长度偏倚使该期望大于直接直线模型的 $\pi R/2$。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 题解。** 固定法向角，命中偏移区间的宽度为 $w(\theta)=a|\cos\theta|+b|\sin\theta|$，由矩形两条相邻边的法向投影长度相加得到。按 $\mu$ 条件抽样，角密度正比于 $w$，归一化常数是 $2(a+b)$。在零至 $\pi/4$ 积分得到
$$
\frac{a/\sqrt2+b(1-1/\sqrt2)}{2(a+b)} .
$$
均匀面积点模型的法向角均匀，所求概率为 $1/4$，与矩形长宽无关。若 $a=b$，两个模型在此特定角区间上的概率相等，但直接直线模型的角密度仍随方向变化。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 题解。** 记直接直线模型的归一化测度为 $P_\mu$，则 $dP_{\rm pt}=L\,dP_\mu/\mathbb E_{\mu}L$。切线对应零弦长，其抽样概率为零，倒数可在此零测集上任意补定义。于是 $\mathbb E_{\rm pt}(G/L)=\mathbb E_{\mu}G/\mathbb E_{\mu}L$，且取 $G=1$ 得 $\mathbb E_{\rm pt}(1/L)=1/\mathbb E_{\mu}L$，两式相除即成立。$G$ 为长弦事件的指示函数时，修正后概率为直接直线模型的 $1/2$，而不是面积点模型未经修正的 $1/3+\sqrt3/(2\pi)$。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 题解。** 投影宽度为 $3|\cos\theta|+|\sin\theta|$，积分为周长 $8$。在给定角区间内两项均非负，所以所求概率为
$$
\frac18\int_0^{\pi/4}(3\cos\theta+\sin\theta)\,d\theta
=\frac{1+\sqrt2}{8}.
$$
法向均匀模型的对应概率为 $(\pi/4)/\pi=1/4$。直接直线模型的概率较大，因为这段内平均宽度超过整个半圈的平均宽度。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 题解。** 由勾股定理知斜边长为五，故 $P=12$，$|K|=4\cdot3/2=6$，直接抽样的均值是 $\pi/2$。固定水平法向后，偏移区间长度为四，按竖直截线积分可得条件期望为 $6/4=3/2$；亦可通过平移和坐标轴反射将直角顶点置于原点、两直角边置于正半轴，再把竖直弦长 $3(1-t/4)$ 在 $t\in[0,4]$ 上按均匀分布求期望。$\pi/2$ 是按宽度加权的方向平均值，不必等于固定方向的条件期望。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 题解。** 设新集合为 $\lambda K+z$。新极值偏移分别是 $\lambda m_K(\theta)+u_\theta\cdot z$ 和 $\lambda M_K(\theta)+u_\theta\cdot z$，宽度变为 $\lambda w_K(\theta)$。其角密度中的分子与分母同时乘以 $\lambda$，保持不变。给定法向，将原均匀偏移 $t$ 映射为 $\lambda t+u_\theta\cdot z$ 即得新的均匀偏移；在这个耦合下，截线内的弦是旧弦同一相似变换的像，每条弦长乘以 $\lambda$。若旧尾为 $\mathbb P(L>h)$，新尾就是 $\mathbb P(L>h/\lambda)$。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 题解。** 圆盘窗口的直线测度是 $2\pi R$；固定角时偏移范围包含 $K$ 全部投影，故扩展弦长对偏移的积分为 $|K|$。再对半圈积分并归一化，得到无条件均值 $|K|/(2R)$。命中直线集的测度则是 $\int_0^\pi w_K=P(K)$，命中概率为 $P(K)/(2\pi R)$。未命中时长度为零，将无条件期望除以命中概率即得 $\pi|K|/P(K)$。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 题解。** 该区域是线段与半径 $r$ 的圆盘的 Minkowski 和，每个方向的投影为两个投影区间的 Minkowski 和，宽度为 $2a|\cos\theta|+2r$。积分得到 $P=4a+2\pi r$。中间矩形的面积为 $4ar$，两端半圆的面积之和为 $\pi r^2$；$a=0$ 时为圆盘。因此
$$
\mathbb E_\mu L=\frac{\pi(4ar+\pi r^2)}{4a+2\pi r}
\longrightarrow\pi r.
$$
平均弦长可以超过区域的厚度 $2r$，因为直接抽样包括斜向截线，而非仅有垂直于长边的截线。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 题解。** 可选法向 $(-4/5,3/5)$（法向反转不改变宽度），投影宽度为 $2(4/5)+3/5=11/5$。协变图为
$$
(2-3h/5)_+(1-4h/5)_+.
$$
当 $0\le h<5/4$，右导数的相反数为 $11/5-24h/25$，于是 $\mathbb P(L>h\mid\theta)=1-24h/55$。当 $h\ge5/4$ 右导数为零，故尾概率为零；最大弦长处的尾概率左极限为 $1-(24/55)(5/4)=5/11$，即最大长度处的点质量。条件均值由尾积分得
$$
\int_0^{5/4}(1-24h/55)\,dh=\frac{10}{11}.
$$
亦等于面积二除以宽度 $11/5$。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 题解。** 当 $0\le h\le a$，相交区域满足 $x\ge h$ 和 $x/a+y/b\le1$；平移后的三角形的斜边条件不构成进一步限制。当 $h<a$ 时，相交区域为直角三角形，其直角边长为 $a-h$、$b(1-h/a)$；当 $h\ge a$ 时重叠面积为零，故
$$
g_K((h,0))=\tfrac12 ab(1-h/a)_+^2.
$$
宽度是 $b$，所以条件尾为 $(1-h/a)_+$（$h\ge0$）。由 $L^2=\int_0^L2h\,dh$ 得到二阶矩 $\int_0^a 2h(1-h/a)\,dh=a^2/3$。直接抽样时 $y$ 在 $[0,b]$ 均匀，$L=a(1-y/b)$ 在 $[0,a]$ 均匀，直接积分得到二阶矩亦为 $a^2/3$。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 题解。** 平移后横向区间为 $[2,3]\cup[4,5]$，与原来的横向集合相交于 $[2,3]$；竖向区间保持 $[0,1]$。因此重叠面积为一。若将每条切片的长度二代入，将得到错误结果 $\int_0^1(2-2)_+\,dt=0$。失效之处在于将两个不相交的区间视为一个长度为二的区间；本例中平移后的第一个区间与原第二个区间重合。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 题解。** 面积为 $g_K(0)$。对于投影区间内部的偏移 $m_K(\theta)<t<M_K(\theta)$，截面长度严格为正：取一个内部点；若其投影不等于 $t$，将它与投影位于 $t$ 另一侧的极值点取适当凸组合，可得到投影为 $t$ 的内部点（内部点邻域内的圆盘随凸组合按正比例缩放）。所以 $\int\mathbf 1_{\{\ell_K>0\}}\,dt=w_K(\theta)$；由 (4.1) 的右差商，$w_K(\theta)=-\partial_+[g_K(hv_\theta)]_{h=0}$。对半圈积分得到 $P(K)$。最后将 $g_K(hv_\theta)$ 角平均为 $\overline G(h)$，由 (4.4) 得 $-\partial_+\overline G(h)/P(K)$，即得所求尾概率。上述计算均仅使用协变图，无需重建原凸体。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 题解。** 法向任意时 $t$ 在 $[-r,r]$ 均匀，弦长为 $2\sqrt{r^2-t^2}$。令 $t=r\sin s$，
$$
\mathbb E_\mu L^3
=\frac{8}{2r}\int_{-r}^r(r^2-t^2)^{3/2}\,dt
=4r^3\int_{-\pi/2}^{\pi/2}\cos^4s\,ds=\frac32\pi r^3.
$$
最后一步利用恒等式 $\cos^4 s=(3+4\cos(2s)+\cos(4s))/8$，其中两个余弦在该区间上的积分为零。用面积 $\pi r^2$、周长 $2\pi r$ 代入 (4.5) 也得到同一值。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解。** 圆心不属于凸包等价于最长间隔严格大于 $1/2$。对指定的一个标签顺序间隔，发生概率为 $(1-1/2)^{4-1}=1/8$。四个事件两两互斥，且不独立：任何两段都过半便要求总和超过一。由互斥事件概率可加性，所求概率为 $4/8=1/2$。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解。** 单个间隔超过 $3/10$ 的概率是 $(7/10)^3$，指定两段都超过该阈值的概率为 $(4/10)^3$，指定三段的概率为 $(1/10)^3$；四段同时超过该阈值的事件不可能发生。对这些事件应用容斥原理并取补，
$$
\Pr(M\le 3/10)=1-4(7/10)^3+6(4/10)^3-4(1/10)^3=\frac{1}{125}.
$$
阈值大于 $1/4$，结果为正；若阈值等于 $1/4$，只有四段完全相等才能满足，连续抽样下概率为零。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解。** $H_4=1+1/2+1/3+1/4=25/12$，所以 $\mathbb EM=H_4/4=25/48$，略大于半圈。各标签锚定间距同分布，其和为一；由期望线性性，单个期望为 $1/4=12/48$。最大间距的选取依赖于全部样本，其期望不同于固定标签间距的期望。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解。** 样本数为三时周长积分前系数为 $12$，面积积分前系数为 $3$。因为 $\sin(\pi s)$ 关于 $1/2$ 对称，
$$
\int_0^1(1-s)\sin(\pi s)\,ds=\frac12\int_0^1\sin(\pi s)\,ds=\frac1\pi.
$$
对面积积分，取原函数 $-\cos(2\pi s)/(2\pi)$ 作分部积分，边界项为 $1/(2\pi)$，余下的余弦积分为零；所以期望周长是 $12/\pi$，期望面积是 $3/(2\pi)$。面积积分采用有向面积项，不应删去其为负的区间。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 解。** 圆周样本联合分布具有整体旋转不变性，因而对于每个固定的射线角度，空弧长度的边缘分布相同。射线与某个样本点重合的事件概率为零。独立均匀抽取射线方向后，给定间隔 $g_1,\ldots,g_n$，射线落在第 $i$ 个弧段的条件概率为 $g_i$。因此对任意有界测试函数 $f$，
$$
\mathbb Ef(G^\circ)=\mathbb E\sum_i G_i f(G_i)
 =n(n-1)\int_0^1 f(s)s(1-s)^{n-2}\,ds .
$$
故密度为 $n(n-1)s(1-s)^{n-2}$，而均值为 $n\mathbb E G_i^2=2/(n+1)$。因为 $2/(n+1)>1/n$，射线选取弧段的长度期望大于固定标签间距的期望。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 解。** 每条中心直线在方向圆上对应两个对径交点。四条线不平行，因此所有八个切点不同，补集有八个连通开弧，与 $2(\binom30+\binom31)=8$ 一致。每个开弧确定一个可实现的符号模式，四个独立且等概率取正负的符号一共有 $16$ 种，故原点位于凸包外的概率为 $8/16=1/2$。独立均匀圆周抽样几乎必然不出现平行向量，所以该计算适用。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解。** 这里 $d=3,n=5$，原点在凸包外的概率为 $2^{-4}[\binom40+\binom41+\binom42]=11/16$。独立球面抽样几乎必然处于一般位置，若凸包边界包含原点，其支撑平面内至多有两个样本向量，线性独立的向量的凸组合不可能为零。因此边界事件的概率为零，内部概率为 $1-11/16=5/16$。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解。** 当 $n=d$，向量线性独立，若有凸组合等于零，系数总和为一，给出非零线性关系，矛盾；内部概率为零。$n=d+1$ 时二项系数之和为 $2^d$，定理的和从 $j=0$ 到 $d-1$，仅不包括 $j=d$ 的一项，所以外部概率为 $(2^d-1)/2^d$、内部概率为 $2^{-d}$。一般位置排除了原点属于凸包边界的情形。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 解。** 当 $n=2d$，$B\sim\operatorname{Bin}(2d-1,1/2)$。映射 $k\mapsto 2d-1-k$ 将概率相等且分别属于 $k\le d-1$ 与 $k\ge d$ 的两侧取值配对，没有不动点，所以在外、在内各为 $1/2$。当 $n=2d+1$，$B'\sim\operatorname{Bin}(2d,1/2)$。同样的配对在 $k=d$ 保留中心取值，原点在凸包外的概率为
$$
\Pr(B'\le d-1)=\frac12\left(1-\frac{\binom{2d}{d}}{2^{2d}}\right).
$$
故内部概率增加 $\binom{2d}{d}/2^{2d+1}$，等于中心取值概率的一半。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 解。** 正三角形的每个顶点的边际分布均为圆周上的均匀分布，而且任意两个顶点的方向夹角 $120^\circ$，向量不平行。但只翻转一个顶点会使其与另两向量的夹角均变为 $60^\circ$，新三点不再构成正三角形，因而联合分布发生改变。原点始终是旋转后正三角形的重心，内部概率为一。三个独立均匀点满足联合符号翻转不变性，在外概率为 $3/4$，内部仅为 $1/4$。

</div>


## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**解。** 在指数表示中，$(E_i/S_n,E_j/S_n)$ 与 $S_n$ 独立。因此
$$
r!s!=\mathbb E(E_i^rE_j^s)
=\mathbb E S_n^{r+s}\,\mathbb E(G_i^rG_j^s).
$$
按 $S_n$ 的密度积分，$\mathbb E S_n^{r+s}=(n+r+s-1)!/(n-1)!$，故混合矩为 $r!s!(n-1)!/(n+r+s-1)!$。特别地，$\mathbb E G_i=\mathbb E G_j=1/n$、$\mathbb E G_iG_j=1/(n(n+1))$，从而协方差为 $-1/(n^2(n+1))$。共同归一化使这两个间隔负相关。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**解。** 第五章的指定间隔同时超阈公式，取全部 $n$ 个间隔，给 $\Pr(m_n>u)=(1-nu)^{n-1}$（$0\le u\le1/n$）；超过 $1/n$ 时概率为零。因此
$$
\mathbb E m_n=\int_0^{1/n}(1-nu)^{n-1}\,du=\frac1{n^2}.
$$
对固定 $x\ge0$，充分大 $n$ 下 $\Pr(n^2m_n>x)=(1-x/n)^{n-1}\to e^{-x}$，故极限为率一的指数分布。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**解。** 记指数样本的最大与第二大值之差为 $D_n$。指数样本无并列。若指定标签达到最大值且大小为 $t$，其他样本要同时小于 $t-u$ 才有 $D_n>u$；对 $u\ge0$，因此
$$
\Pr(D_n>u)=n\int_u^\infty e^{-t}(1-e^{-(t-u)})^{n-1}\,dt
=n e^{-u}\int_0^\infty e^{-s}(1-e^{-s})^{n-1}\,ds
=e^{-u}.
$$
最后一次积分令 $v=1-e^{-s}$。实际间隔差乘 $n$ 与 $D_n/(S_n/n)$ 同分布。$S_n/n$ 依概率趋于一，由 Slutsky 定理得到所求极限；无需 $D_n$ 与分母独立。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**解。** 阈值 $\log n/n$ 对应 $x=0$，超限数趋于均值为一的 Poisson 分布。至多一个的概率极限为 $e^{-1}(1+1)=2/e$。而（7.1）的分布函数连续，第二问的概率极限为 $\exp(-e^{-b})-\exp(-e^{-a})$。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**解。** 两点在圆周上的最短角距离若为 $\theta\in[0,\pi]$，欧氏距离是 $2\sin(\theta/2)$，这在整个区间上单调递增。因此最远点到最近样本的欧氏距离照例题 7.3 为 $\rho_n=2\sin(\pi M_n/2)$。Taylor 界给 $|\rho_n-\pi M_n|\le C M_n^3$。定理 7.2 给 $nM_n/\log n\to1$ 依概率，故 $nM_n^3\to0$ 依概率，所求中心化量与 $nM_n-\log n$ 的差依概率趋零，Gumbel 极限不变。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**解。** 规则多边形的间隔恒为 $1/n$，周长和面积分别是 $2n\sin(\pi/n)$、$(n/2)\sin(2\pi/n)$。展开这两式可得
$$
D_{L,n}=\frac{\pi^3}{3n^2}-\frac{\pi^5}{60n^4}+O(n^{-6}),\qquad
D_{A,n}=\frac{2\pi^3}{3n^2}-\frac{2\pi^5}{15n^4}+O(n^{-6}).
$$
故 $n^4(D_{A,n}-2D_{L,n})\to-\pi^5/10$，而随机时为 $-12\pi^5$。相差的因子是 $120=5!$；五次幂和的随机极限为规则等分的此倍数。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**解。** 对角项用 $\mathbb E G_i^6=6!(n-1)!/(n+5)!$，不同指标的项用 $\mathbb E G_i^3G_j^3=(3!)^2(n-1)!/(n+5)!$，所以
$$
\begin{aligned}
\mathbb E Q_n&=\frac{6}{(n+1)(n+2)},\\
\mathbb E Q_n^2&=\frac{720n+36n(n-1)}{n(n+1)(n+2)(n+3)(n+4)(n+5)}\\
&=\frac{36n+684}{(n+1)(n+2)(n+3)(n+4)(n+5)} .
\end{aligned}
$$
展开分母的乘积，$\mathbb E Q_n^2=36n^{-4}+144n^{-5}+O(n^{-6})$；同时 $(\mathbb E Q_n)^2=36n^{-4}-216n^{-5}+O(n^{-6})$。相减得方差极限 $360$，这是从有限样本矩直接算得的，而非仅凭分布收敛换极限。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**解。** 前题给 $\mathbb E P_{3,n}=6n^{-2}-18n^{-3}+O(n^{-4})$。练习 7.1 同样给 $\mathbb E P_{5,n}=120/((n+1)(n+2)(n+3)(n+4))=O(n^{-4})$。因 $0\le G_i\le1$，更高次和也不超过五次和。因此（8.1）的三次项以外，只贡献 $O(n^{-4})$ 的期望。乘 $n^3$ 后两个极限分别为 $-6\pi^3$ 和 $-12\pi^3$。依分布收敛本身不控制未截断期望，例如值为 $j$、概率为 $1/j$，其余为零的变量依概率趋零，期望却恒为一。且此题的期望要看比（8.2）中心化尺度更小的项，所以直接利用精确矩更合适。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**解。** 由正弦的三阶余项及 $|\sin z|\le |z|$，有 $C_n=4\pi^2P_{2,n}+O(P_{4,n})$。由引理 8.1，$n^{3/2}P_{4,n}\to0$ 依概率，所以只需处理 $nP_{2,n}=Y_{2,n}/T_n^2$ 的同分布表示。它趋于 $2$；在 $(1,2)$ 处的偏导为 $(-4,1)$，照定理 8.2 的余项估计，其中心化波动是 $n^{-1/2}\sum_i(E_i^2-4E_i+2)$ 再加依概率趋零的量。括号均值零，方差 $(4!-2^2)+16(2!-1)-8(3!-2)=4$。故 $nC_n\to8\pi^2$ 依概率，且 $\sqrt n(nC_n-8\pi^2)\xrightarrow{d}\mathcal N(0,64\pi^4)$。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**解。** 按前题和定理 8.2，中心分别是 $2,6$，两分量的线性化项来自同一个指数样本，单个样本的贡献是 $(E^2-4E+2,E^3-18E+12)$。二者的任意线性组合都具有有限方差，所以由一维中心极限定理与 Cramér–Wold 判据可得联合正态极限。协方差是
$$
(5!-2\cdot6)-18(3!-2)-4(4!-6)+72(2!-1)=36.
$$
两个方差为 $4$ 和 $360$，故相关系数为 $36/\sqrt{4\cdot360}=3/\sqrt{10}$。这两个幂和的波动相关但没有完全重合，不同于（8.2）中取自同一个三次幂和的面积与周长波动。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 题解。** 中位数解 $e^{-\lambda\pi r^2}=1/2$，所以是 $\sqrt{(\log2)/(\lambda\pi)}$。由 $S_1=\lambda\pi R_1^2$ 是率一的指数变量，得 $\mathbb E R_1^2=1/(\lambda\pi)$。强度乘四时，整个距离分布在空间上缩短为原来的一半，因为 (9.2) 只含乘积 $\lambda r^2$。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 题解。** 把条件平方并乘 $\lambda\pi$，得 $S_2\le4S_1$，即独立指数 $S_2-S_1$ 不超过 $3S_1$。给定 $S_1=t$，概率为 $1-e^{-3t}$；按 $S_1$ 的密度积分得 $\int_0^\infty(1-e^{-3t})e^{-t}\,dt=1-1/4=3/4$。尺度 $\lambda\pi$ 已在比例里相消。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 题解。** 对 $u\ge0$，条件事件下 $R_1^2-r_0^2>u$，等价于半径 $r_0$ 至 $\sqrt{r_0^2+u}$ 的环内也无点。它和原空盘不相交，计数独立；环的面积为 $\pi u$，故条件生存函数为 $e^{-\lambda\pi u}$。平方距离增量服从率 $\lambda\pi$ 的指数分布，均值为 $1/(\lambda\pi)$。这不是说距离本身减掉 $r_0$ 也还是同一指数分布。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 题解。** 令固定的 $d=\lambda\pi r^2$。每点命中概率为 $d/n$，所以无点概率 $(1-d/n)^n$。当 $n$ 足够大，$n\log(1-d/n)=-d-d^2/(2n)+O(n^{-2})$；重新取指数得 $e^{-d}(1-d^2/(2n)+O(n^{-2}))$。前因子是 Poisson 无点概率，首个乘性修正为 $-d^2/(2n)$。这里圆盘固定、外区域面积随 $n$ 增大，不能把 $d$ 同阶增大仍用这一余项。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 题解。** 相距至少 $2r$ 时交面积为零（外切点面积零），并面积为 $2\pi r^2$，故联合概率 $e^{-2\lambda\pi r^2}$，恰等于边缘乘积。重合时两个空盘事件实际是同一件事，联合概率为 $e^{-\lambda\pi r^2}$，严格大于边缘乘积（$r>0$）。中间相距给介于两者之间的联合概率，因为两盘的交面积从零变成 $\pi r^2$ 的某个中间值。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**练习 10.1 题解。** $J(0)=v_R$，所以 $\kappa(0)=e^{-2\lambda v_R}(e^{\lambda v_R}-1)=p(1-p)$。当距离至少 $2R$，交面积为零，协方差为零。距离恰等于 $R$ 时，在每个圆心看，对应弦的一侧扇形角为 $2\pi/3$。每片弓形面积为扇形 $\pi R^2/3$ 减三角形 $\sqrt3R^2/4$，两片相加 $J(z)=(2\pi/3-\sqrt3/2)R^2$，代进 (10.1) 即可得到该距离的协方差。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**练习 10.2 题解。** 在 $\|z\|<2R$，$0\le J(z)\le v_R$，故 (10.1) 统一展开为 $\lambda J(z)+O_R(\lambda^2)$，在这一区间外两项同为零。由
$$
\int_{\mathbb R^2}J(z)\,dz
=\int\int\mathbf1_{B(0,R)}(x)\mathbf1_{B(0,R)}(x-z)\,dx\,dz
=v_R^2
$$
可知 $\sigma^2=\lambda v_R^2+O_R(\lambda^2)$。误差只积过面积有限的支持域，因此确实还是二阶。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**练习 10.3 题解。** $p=1-e^{-\lambda\pi R^2}$，只依赖 $\lambda R^2$。将 $z=Rz'$，交面积 $J_R(Rz')=R^2J_1(z')$，所以 $\kappa_{\lambda,R}(Rz')=\kappa_{\lambda R^2,1}(z')$。在积分中还有 $dz=R^2 dz'$，故 $\sigma^2(\lambda,R)=R^2\sigma^2(\lambda R^2,1)$。同样的平均覆盖率不能单独确定物理面积量的方差尺度；两者相关范围还随 $R$ 改变。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**练习 10.4 题解。** 设从方窗左侧去掉宽度 $c>0$ 的一条，充分大时其面积为 $cL$。由 (10.3)，该带的中心化面积除以 $L$，方差不超过 $c\sigma^2/L\to0$，且已中心化，故在均方意义下消失。若不中心化，该带覆盖面积的均值是 $pcL$；除以 $L$ 后仍有均值 $pc$，上面的方差界反而说明它趋向常数 $pc$，不能忽略。这与「覆盖比例」除以 $L^2$ 时可以忽略不是同一个尺度。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**练习 10.5 题解。** 若 $\alpha>0$，则 $b\to\infty$，固定留缝相对块边趋零；若 $\alpha<1$，块边相对整个窗口趋零，因此可同时有 $k b/L\to1$、丢弃面积比例趋零。块方差和的标准差等价于 $\sigma L$，单块最坏大小除以它至多 $L^{2\alpha-1}$ 的常数倍。要从这个统一上界直接推出对所有正阈值的 Lindeberg 条件，需 $2\alpha-1<0$。所以两步合起来可选 $0<\alpha<1/2$。超过此范围不代表极限必失败，只是这条粗上界不够用。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**11.1** 四个连续均匀点的凸包为一个线段，两个端点必为全部顶点，故 $\mathbb E M_3=2/4=1/2$。直接从 $P(X_{(3)}\le x)=x^3$ 得 $\mathbb E X_{(3)}=\int_0^1(1-x^3)dx=3/4$，由对称性最小值期望为 $1/4$。预计覆盖长度 $3/4-1/4=1/2$，因此遗漏长度也是 $1/2$。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**11.2** 总样本数 $N=7$，凸包总有两个端点，其他五个标签是非顶点。故后面三个点全命中的概率是 $\mathbb E C_4^3=(5\cdot4\cdot3)/(7\cdot6\cdot5)=2/7$，不是把单点的边际命中率直接立方。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**11.3** 每个圆周样本点处的支撑切线只与凸包相交于该点，因此所有互异的采样点都是顶点，$V_n=n$。凸包与圆周的交集仅含这些点：圆周上两个不同点的非平凡凸组合必在圆盘内部。圆周均匀分布无原子，所以这个有限集的质量 $C_n=0$。面积趋近 $\pi$ 是二维 Lebesgue 面积的说法，而这里核验点只分布于一维圆周，两量不应混同。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**11.4** 两个留出标签必须恰好是仅有的两个非顶点，因此概率为 $\binom22/\binom62=1/15$。跨不同点云取平均时，条件概率是 $(6-V_6)(5-V_6)/(6\cdot5)$；这是顶点数的二次函数，只给出一阶平均不足以求函数的平均，还需要二阶信息。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**11.5** 一阶矩为 $1-\mathbb E V_{n+1}/(n+1)$，二阶矩为 $\mathbb E[(n+2-V_{n+2})(n+1-V_{n+2})]/[(n+2)(n+1)]$。二者按“二阶矩减一阶矩的平方”组合即是方差。单位区间上 $V_4=V_5=2$，$n=3$ 时一阶矩 $1/2$、二阶矩 $(3\cdot2)/(5\cdot4)=3/10$，所以方差为 $3/10-1/4=1/20$。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**12.1** 在 $\delta\le1$ 时，平方根因子 $\sqrt{2-u}$ 介于 $1$ 和 $\sqrt2$，于是 $4\delta^{3/2}/(3\pi)\le p(\delta)\le4\sqrt2\delta^{3/2}/(3\pi)$。令 $u=\delta s$ 得 $p(\delta)/\delta^{3/2}=(2/\pi)\int_0^1\sqrt{s(2-\delta s)}\,ds$，可用可积上界 $\sqrt{2s}$ 支配，极限为 $(2/\pi)\sqrt2\int_0^1\sqrt s\,ds=4\sqrt2/(3\pi)$。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**12.2** 移原点到查询点后，设任意两个中心向量为 $a,b$。每个分量绝对值最多 $1/2$，扰动 $\Delta a,\Delta b$ 的分量至多 $\eta$。展开行列式差，两个线性项各自不超过 $\eta$，其二次项不超过 $2\eta^2$，合计 $2\eta+2\eta^2<1/4$，不足以改变三个循环行列式的符号。盒子面积为 $(2\eta)^2$，拉回后的面积为 $(2\eta)^2\delta^{3/2}$，故均匀概率质量为 $(2\eta)^2\delta^{3/2}/\pi$。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**12.3** 当 $0<\delta\le b n^{-2/3}$ 时，$np(\delta)\le A b^{3/2}\le1/2$。因此非覆盖概率至少为 $1/2$；在该区间里深度密度 $2(1-\delta)\ge1$。逐层积分得 $\mathbb E M_n\ge (b/2)n^{-2/3}$，其中 $b$ 已给出明确数值。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**12.4** 统一放大把单位盘内独立均匀样本送到半径为 $R$ 的盘内，遗漏面积乘 $R^2$，所以平均绝对遗漏面积上界为 $6\pi R^2 n^{-2/3}\int_0^\infty e^{-cu^{3/2}}du$。顶点计数在可逆缩放下保持不变，变化的只是面积单位，不是哪些点为极点，故其平均值没有 $R^2$ 因子。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**12.5** 线性变换 $(x_1,x_2)\mapsto(ax_1,bx_2)$ 把单位圆盘的均匀分布送成椭圆的均匀分布，也与取凸包交换。它将每个区域的面积乘 $ab$，故椭圆平均绝对遗漏面积精确等于单位圆盘的相应平均值乘 $ab$，归一化的漏盖比例完全同分布。可逆仿射变换保持顶点，因此两者的平均顶点数相等，增长阶均为 $n^{1/3}$。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**解。** 坐标乘 $\sqrt{\lambda}$ 后，新面积是旧面积的 $\lambda$ 倍；新平面上面积为 $v$ 的集合对应旧面积 $v/\lambda$，故其中原来的平均点数是 $v$。不交集合仍来自不交原像，所以新点场强度为 $1$。所有最近种子的比较同时伸缩，不会改变单元对应关系。若用下标指明强度，则
$$
A_{*,\lambda}\ \overset d=\ \lambda^{-1}A_{*,1},
\qquad
|C_{0,\lambda}|\ \overset d=\ \lambda^{-1}|C_{0,1}|.
$$
典型面积均值变为原来的 $1/\lambda$，方差变为 $1/\lambda^2$ 倍；脚下单元均值则同样缩成 $1/\lambda$ 倍。也可从 $\lambda\mathbb E[A_{*,\lambda}^2]=\lambda^{-1}\mathbb E[A_{*,1}^2]$ 看出最后一项。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**解。** 原点与另一种子 $z$ 的分界线距原点 $|z|/2$。以原点为心的圆盘可以贴到最近一条这样的分界线，但不能越过它，故 $R_*=\tfrac12\min_{z\in\Pi}|z|$。概率事件等价于半径 $2r$ 的圆盘没有其它种子，故
$$
\mathbb P(R_*>r)=e^{-4\pi\lambda r^2},\qquad
\mathbb E R_*^2=\int_0^\infty e^{-4\pi\lambda u}\,\mathrm du
=\frac1{4\pi\lambda}.
$$
圆盘平均面积是 $1/(4\lambda)$；除以单元平均面积 $1/\lambda$ 得 $1/4$。这里算的是两个平均的比，不是对每个单元先算圆盘所占比例再取平均。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**解。** $D_y$ 与 $D_{-ty}$ 的中心距离为 $(1+t)|y|$，等于两半径之和。这两个开盘相切且不交，所以两次无点事件独立，有
$$
\mathbb P(y,-ty\in V_*)=e^{-\lambda\pi(1+t^2)|y|^2}.
$$
相反，对于同向且 $t>1$，中心间距 $(t-1)|y|$ 恰等于两半径之差，因此 $D_y\subset D_{ty}$。两事件同时发生只是较大盘无点，概率为 $e^{-\lambda\pi t^2 |y|^2}$，严格大于两边缘概率乘积。相反的射线让排除区域互不碰撞，相同的射线则让它们完全嵌套。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**解。** 写 $A=A_*$，$f(u)={\bf1}_{\{u>a\}}$，并令 $A'$ 为独立同分布副本。因 $f$ 单调不减，
$$
2\operatorname{Cov}(A,f(A))
=\mathbb E[(A-A')(f(A)-f(A'))]\ge0.
$$
期望存在，因为 $f$ 有界且 $A$ 可积。由（13.4）和 $\lambda\mathbb E A=1$，
$$
\mathbb P(|C_0|>a)-\mathbb P(A_*>a)
=\lambda\operatorname{Cov}(A,f(A))\ge0.
$$
如果门槛两侧都有正概率，即 $\mathbb P(A>a)>0$ 且 $\mathbb P(A\le a)>0$，两份独立副本有正概率分处两侧，协方差严格大于零。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**解。** 在按种子取的模型中先在原点添一颗。原点到最近左右种子的距离 $U,V$，由不交区间的计数独立性和零点概率，分别是独立的速率 $\lambda$ 的指数变量。单元边界在两侧相邻种子的中点，因此长度 $A=(U+V)/2$。卷积给 $U+V$ 的密度 $\lambda^2 u e^{-\lambda u}$（$u>0$），变量替换得
$$
f_*(a)=4\lambda^2 a e^{-2\lambda a}\quad(a>0),\qquad \mathbb E A=\frac1\lambda.
$$
一维的添点公式也由有限窗 Poisson 计数证明，而（13.4）的证明在一维只把面积换成长度，因此按位置取的长度密度是
$$
f_0(a)=\lambda a f_*(a)=4\lambda^3 a^2e^{-2\lambda a}\quad(a>0).
$$
它是形状参数 $3$、速率 $2\lambda$ 的 Gamma 密度，均值为 $3/(2\lambda)$，可直接用分部积分算出。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**解。** 除去平行或重合的零强度例外，每条随机线与固定直线至多相交一次，所以命中不同不交线段的参数集合也互不交（公共端点只贡献零强度）。由（14.1），交点是在固定直线上强度为 $2\rho$ 的齐次 Poisson 点过程。向左、向右分别先走 $u,v\ge0$ 而不遇交点的联合概率为 $e^{-2\rho(u+v)}$，因此到最近交点的两距离独立且均是速率 $2\rho$ 的指数变量。截段长度是两者的和，卷积给其密度 $(2\rho)^2\ell e^{-2\rho\ell}$（$\ell>0$），并非单个指数距离的密度。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**解。** $R>r$ 的概率与包含半径 $r$ 圆盘的概率相同，因为恰与固定半径相等是零概率。由（14.2），$\mathbb P(R>r)=e^{-2\pi\rho r}$，故
$$
\mathbb E(\pi R^2)=2\pi\int_0^\infty r e^{-2\pi\rho r}\,\mathrm dr=\frac{1}{2\pi\rho^2}.
$$
除以 $\mathbb E|Z|=\pi/(2\rho^2)$，得到平均面积之比 $1/\pi^2$。这个比较的圆盘须以原点为心；不等于对每个多边形选最佳圆心后所能达到的面积。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**解。** $Z$ 是凸集，所以两点同在其中等价于由它们与原点张出的直角三角形被包含。其周长为 $r+s+\sqrt{r^2+s^2}$，联合概率为
$$
e^{-\rho(r+s+\sqrt{r^2+s^2})}.
$$
一位置概率乘积为 $e^{-2\rho(r+s)}$，所以联合概率是乘积的 $e^{\rho(r+s-\sqrt{r^2+s^2})}$ 倍，且严格大于一倍。换成相反方向，凸包成为长度 $r+s$ 的线段，其 $p$ 为 $2(r+s)$，故联合恰等于两个边缘概率的乘积。此时分隔原点到左右两段的线本来就是两批互不相交的参数。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**解。** 把两圆盘代入（14.4），周长差为 $2\pi t$，故条件概率是 $e^{-2\pi\rho t}$，与已知半径 $R$ 无关（$R,t\ge0$）。对一般的 $K$，因为 $0\in K$ 且 $K$ 凸，每个 $x\in K$ 都有 $x/b\in K$，所以 $K\subset bK$。投影宽度按 $b$ 倍伸缩，$p(bK)=b p(K)$，再代入（14.4）得
$$
\mathbb P(bK\subset Z\mid K\subset Z)=e^{-\rho(b-1)p(K)}.
$$
这个条件化只改变不许出现的那批线，没有使其它方向的点场密度增加。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**解。** 将周长写成各条实际边所属直线的贡献之和；几乎必然不存在重合直线，所以每条边计一次。添点公式只用参数窗口内给定计数后独立取样的性质，在这里将 $\lambda\,\mathrm dx$ 换成 $\rho\,\mathrm d\theta\,\mathrm dt$ 即可。删去待考察的那一条线，再把它作为 $\ell(\theta,t)$ 添回。设 $x\in\ell(\theta,t)$：如果已有直线把它与原点隔开，添回后也不可能在原点一格的边上；否则添线把原有单元在这条线处的截段留下作为边。忽略端点等长度为零的例外，段长的期望等于沿 $\ell(\theta,t)$ 积分 $e^{-2\rho|x|}$，这是其它线未分隔 $x$ 与原点的概率。

写 $x=t n_\theta+s(-\sin\theta,\cos\theta)$，对固定 $\theta$，$(t,s)$ 是正交坐标。于是
$$
\mathbb E p(Z)
=\rho\int_0^\pi\int_{\mathbb R}\int_{\mathbb R}
 e^{-2\rho|t n_\theta+s(-\sin\theta,\cos\theta)|}\,\mathrm ds\,\mathrm dt\,\mathrm d\theta
=\rho\pi\,\mathbb E|Z|=\frac{\pi^2}{2\rho}.
$$
末步用（14.3），也能直接对该径向积分使用极坐标。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**解。** 系数方向的角度为 $\arctan(t^3)$，其速度 $3t^2/(1+t^6)$，在 $t=0$ 正好为零。由（15.2），均值为
$$
\frac1\pi\bigl[\arctan(t^3)\bigr]_{-1}^{1}=\frac12.
$$
直接看，几乎必然 $X_1\ne0$，且全实轴只有一个解 $t^3=-X_0/X_1$。这个解在 $[-1,1]$ 当且仅当 $|X_0|\le|X_1|$。两独立标准高斯的绝对值可交换且平局概率为零，故事件概率正是一半。模型在某时刻的导数方差可退化，仍不影响整段的均值公式。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**解。** $G(t)=(\cos2t,\sin2t)$ 已经是单位向量，$|G'|=2$，所以平均零点数为 $(2/\pi)\cdot2\pi=4$。因两个系数不会同时为零，任一时刻附近总有一个可作非零除数；把区间分成有限小段即可应用局部证明。事实上，几乎必然 $(X_0,X_1)\ne(0,0)$，从而 $F(t)=R\cos(2t-\phi)$ 且 $R>0$，整段恰走过两个周期，每周期两个零；两端恰为零的概率为零，所以并无首尾重复的问题。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**解。** 因 $h(t)=1+t^2$ 严格正，乘上它既不增也不减任何零点。归一化的系数向量也不变，因为 $\frac{hG}{|hG|}=\frac G{|G|}$；故两均值都是 $\arctan(1)/\pi=1/4$。代数上，令加波浪号的量属于乘后函数，有 $\widetilde A=h^2 A,\ \widetilde B=h^2 B+hh'A,\ \widetilde C=h^2 C+2hh'B+(h')^2 A$。代入得 $\widetilde A\widetilde C-\widetilde B^2=h^4(AC-B^2)$；与分母 $\widetilde A=h^2 A$ 相除后，密度的协方差比恰好保持。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**解。** 可将 $Y$ 写成 $\rho X+\sqrt{1-\rho^2}\,Z$，其中 $X,Z$ 独立标准高斯，于是属于定理 15.1 的有限和。直接计算 $A=1+2\rho t+t^2,\ B=\rho+t,\ C=1$，所以
$$
\varrho(t)=\frac{\sqrt{1-\rho^2}}{\pi((t+\rho)^2+1-\rho^2)}.
$$
对 $t>0$ 积分，令 $s=(t+\rho)/\sqrt{1-\rho^2}$，得到 $1/2-\pi^{-1}\arctan(\rho/\sqrt{1-\rho^2})=1/2-\pi^{-1}\arcsin\rho$。它随 $\rho$ 严格下降；若两个系数更倾向同号，唯一的根更倾向落在负半轴。这里正根至多一个，均值也就是有正根的概率。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**解。** $F(0)=0$ 是确定事件，故 $A(0)=0$，定理的点态非退化条件在该点失败。几乎必然 $X_1\ne0$ 且 $X_0\ne0$，所以两根 $0$ 与 $-X_0/X_1$ 不同。后者进到 $[-1,1]$ 的概率为 $1/2$，故期望是 $1+1/2=3/2$。在 $t\ne0$ 的两段可除掉非零因子 $t$，密度与线性函数相同；积分只给 $1/2$。漏掉的是在零位置集中成一个点质量的确定根，不是连续密度在那一点的可去奇点。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**解。** 多项式是 $\xi_0+\sqrt2\,\xi_1t+\xi_2t^2$。几乎必然 $\xi_2\ne0$；固定 $\xi_1,\xi_2$ 后，判别式为零只要求 $\xi_0$ 等于一个指定值，其条件概率为零。于是实根数只有零或二两种，期望等于有两根的概率乘二。由（16.2），期望为 $\sqrt2$，所以概率为 $1/\sqrt2$。这里不需要另把「一根二重实根」放进概率表，因为该项概率为零。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**解。** $F(t)$ 的方差为 $w_0+w$，导数方差为 $wk^2$，二者协方差为零，所以密度恒为 $k\sqrt{w/(w+w_0)}/\pi$，全段均值是 $2k\sqrt{w/(w+w_0)}$。另一方面，变动部分可以写成振幅 $\sqrt{w(X_1^2+X_2^2)}$ 的余弦。它和常数偏移相比较，若振幅较大就恰有 $2k$ 个零，较小就没有；边界相等的概率为零。给定 $X_0$，较大的事件是 $X_1^2+X_2^2>w_0X_0^2/w$。两独立标准高斯的平方和尾概率为 $e^{-s/2}$，再对 $X_0$ 用高斯积分，概率就是 $\mathbb E e^{-w_0X_0^2/(2w)}=\sqrt{w/(w+w_0)}$。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**解。** 在 $t=1$，式（16.5）的权重均匀分布在 $0,\ldots,n$。均值为 $n/2$、二次矩为 $n(2n+1)/6$，故方差 $n(n+2)/12$，于是
$$
\varrho_{\mathrm{Ka},n}(1)=\frac1\pi\sqrt{\frac{n(n+2)}{12}}.
$$
把奇数次系数换号不改联合律，故零点密度关于原点偶对称，$-1$ 的读数相同。在 $t=0$，$F(0)=\xi_0,F'(0)=\xi_1$，二者独立且方差均一，因此密度为 $1/\pi$（这里 $n\ge1$）。这也说明不能把（16.5）中的 $1/t$ 单独理解成真正的零点密度奇点。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**解。** 在 $0\le t\le r<1$，$N t^n/(1-t^{2N})\to0$，且（16.3）的密度被 $(\pi(1-t^2))^{-1}$ 支配。用支配收敛及偶对称，极限为 $\frac2\pi\int_0^r(1-t^2)^{-1}dt=(2/\pi)\operatorname{artanh}r$。倒序多项式把 $|t|>R$ 的根变为 $0<|s|<1/R$ 的根且不改律，故在这一带的极限为 $(2/\pi)\operatorname{artanh}(1/R)$。边界点和零点 $0$ 不影响期望，因为单个固定位置的零概率为零。这些固定区域的期望都保持有界，不能产生随 $n$ 发散的对数项。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**解。** 记 $t_N=1-s/N$。对 $s>0$ 固定，$N(1-t_N^2)\to2s$，$t_N^{n}\to e^{-s}$，$t_N^{2N}\to e^{-2s}$。将（16.3）除以 $N$ 得极限
$$
\frac1{2\pi}\sqrt{\frac1{s^2}-\frac1{\sinh^2 s}} .
$$
差非负因为 $\sinh s\ge s$。用 $s=N(1-t)$ 把所求期望写成 $\int_0^c \varrho_{\mathrm{Ka},n}(1-s/N)/N\,ds$。对充分大 $N$，整个区间中的 $t$ 至少为 $1/2$；式（16.5）及 $\operatorname{Var}_t(k)\le n^2/4$ 给被积函数至多 $n/(\pi N)\le1/\pi$。支配收敛得到常数 $\frac1{2\pi}\int_0^c\sqrt{s^{-2}-\sinh^{-2}s}\,ds$。在 $s=0$ 处，$\sinh s=s+s^3/6+O(s^5)$，根号项趋 $1/\sqrt3$，所以这个积分没有真正的端点奇性，也与练习 16.3 的缩放值一致。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**17.1。** 在单位圆上 $F=0$ 当且仅当 $t=0,1/2$，各处为二重零（余弦的二次系数不为零）。对每个 $u\in(-\varepsilon,0)$，$F(t)=u$ 有四解；正 $u$ 无解。余面积给 $\mu_\varepsilon(\mathbb T)=(4\varepsilon)/(2\varepsilon)=2$，满足 $2n=4$ 的上界。对本例，两个零点小邻域各贡献一，因为负侧有两个分支，上下对称近零带的另一半没有交点，恰好抵消；因而会趋于两个不同零点的计数。但这不是引理在重零时的一般断言，更不能据此给重数加权。本题明确区分了“总量上界不需要简单”与“弱极限由本例另外核对”。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**17.2。** 两点值是三个独立标准高斯分别与两个向量 $(a,b\cos2\pi t,b\sin2\pi t)$、$(a,b\cos2\pi s,b\sin2\pi s)$ 的内积。它们的 Gram 矩阵就是协方差。若向量成比例，因首坐标 $a>0$ 相同，比例必须为一；再由 $b>0$ 和正弦余弦同时相等，得到 $t=s$ 模一。不同圆周点因此线性无关，两点协方差正定。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**17.3。** 在二点公式中取 $\Psi(t,s)=\mathbf1_I(t)\mathbf1_J(s)$，得 $\mathbb E[N_I N_J]=\int_I\int_J R_2(t,s)\,ds\,dt$。记一阶零点密度为 $R_1$，由第十五章公式，两均值相乘为 $\int_I\int_J R_1(t)R_1(s)\,ds\,dt$。相减即得协方差的积分。因 $I\cap J=\varnothing$，任何一个点不可能在乘积计数里同时充当两个位置，所以没有重复计同一个零点的项。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**17.4。** 两点值为 $aZ_0+bZ_1$ 与 $aZ_0-bZ_1$，其协方差行列式为 $(2ab)^2$，零点处联合密度 $1/(4\pi ab)$。固定两值为零等价于固定 $Z_0=Z_1=0$，未限制独立的 $Z_2$。两导数为 $2\pi b Z_2$ 和 $-2\pi b Z_2$；绝对乘积期望为 $4\pi^2b^2$。相乘得 $R_2(0,1/2)=\pi b/a$，不能把绝对乘积的期望拆开。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**17.5。** 最高频率是二，且样本几乎必然非恒定，由引理的水平交点上界得 $N\le4$。系数向量前三个坐标已经是 $(1,\cos2\pi t,\sin2\pi t)$，在不同圆周点不成比例；加上第四项不会使之成比例。因此两点协方差非退化。于是 $N(N-1)\le12$，给阶乘矩的上界 $12$；又 $N^2\le4N$，故 $\operatorname{Var}N\le4\,\mathbb E N-(\mathbb E N)^2$。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**18.1。** 除以总方差 $a^2+b^2$ 后，$r(u)=(1+\cos 2\pi u)/2$。因此 $\lambda=2\pi^2$、$\kappa=8\pi^4$，系数是 $4\pi^4/(8\pi\sqrt{2\pi^2})=\pi^2/(2\sqrt2)$。由显式密度 $R_2(u)=\pi\sin(\pi u)/(1+\cos^2(\pi u))^{3/2}$，除以 $u$ 后趋于 $\pi^2/2^{3/2}$，与其相同。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**18.2。** 此时有两零点的概率为 $1/\sqrt{3+1}=1/2$，故 $N=0,2$ 各一半。于是 $\mathbb E N=1,\ \operatorname{Var}N=1,\ \mathbb E[N(N-1)]=1$。均值一的 Poisson 计数在这三个量上都相同；例如事件 $N=1$，该高斯曲线概率为零，Poisson 概率却为 $e^{-1}$。本例说明甚至同时匹配前两个矩和阶乘矩，也不能推出点过程的分布。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**18.3。** 此时 $v=\lambda,w=0,\eta=0$，值协方差行列式为一，二点密度公式给 $R_2=\lambda/\pi^2$。而一阶密度由第十五章为 $\sqrt\lambda/\pi$，其平方就是这个值。对 $\cos^4(\pi u)$，在 $u=1/2$ 是四阶零，所以所需三个值皆零；在原点展开 $\cos^4(\pi u)=1-2\pi^2u^2+O(u^4)$，得 $\lambda=4\pi^2$，故 $R_2(1/2)=4$。这个协方差合法，因为 $\cos^4(\pi u)=(3+4\cos2\pi u+\cos4\pi u)/8$ 是非负系数组合，并且圆周不同点处绝对值小于一。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**18.4。** 用平稳性先积去第一个坐标，得 $\mathbb E M_h=2\int_0^h R_2(u)\,du$，因为 $R_2$ 关于位移反演对称。令 $c=(\kappa-\lambda^2)/(8\pi\sqrt\lambda)$，则由 $R_2(u)=cu+o(u)$ 得 $\mathbb E M_h=ch^2+o(h^2)$。若至少出现一对不同零点，则 $M_h\ge2$，用 Markov 不等式得该概率不超过 $\mathbb E M_h/2=(c/2)h^2+o(h^2)$；没有断言上界自动取等。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**18.5。** 用同一批 $Z_0,L$ 表示不同参数下的 $C$，由 $L>0$ 几乎必然可知 $C=-aZ_0/(bL)\to0$，于是 $|C|<1$ 的指示趋于一，两个位移 $\arccos C/\pi$ 与 $1-\arccos C/\pi$ 都趋于 $1/2$。对任意有界连续测试函数，直接对这两项求和后用支配收敛，积分极限为两倍在 $1/2$ 处的值，故弱极限是 $2\delta_{1/2}$。当 $a=0$，两个零点恰总是相隔半圈，同时 $F(t+1/2)=-F(t)$，二点值在同一位置差上退化；弱极限把原先的密度集中成原点过程的奇异位移质量。

</div>

## 第十九章

<div data-mb-solution="ch19-sol01" data-mb-for="ch19-ex01">

**解。** $\arccos(1/2)=\pi/3$，两者异号概率为 $1/3$。由于整体翻号交换「全正」与「全负」，而同号概率是 $2/3$，全正概率为 $1/3$。若 $\rho=-1/2$，夹角为 $2\pi/3$，异号概率为 $2/3$，全正概率是 $(1-2/3)/2=1/6$。若 $\rho=-1$，标准化坐标是 $(Y,-Y)$，边际为零的概率为零，故符号积等于 $-1$ 几乎处处，期望为 $-1$。

</div>

<div data-mb-solution="ch19-sol02" data-mb-for="ch19-ex02">

**解。** 第一个和第二个坐标独立，$\rho_{12}=0$。所有方差均为一，且独立性给 $\rho_{13}=\rho_{23}=-1/\sqrt2$。三点公式因此给
$$
\frac18+\frac{1}{4\pi}(0-\pi/4-\pi/4)=0.
$$
直接看，如果 $G_1,G_2$ 都正，则 $G_1+G_2>0$，第三坐标必负，所以全正不可能。这也说明三点公式可以处理一个坐标由另两个决定的奇异高斯向量。

</div>

<div data-mb-solution="ch19-sol03" data-mb-for="ch19-ex03">

**解。** 写 $R_\perp=\sqrt{G_1^2+G_2^2}$。除概率零的 $R_\perp=0$ 外，波形的振荡部分只是一条振幅为 $R_\perp$ 的移相余弦。在一个整周期内，水平线高度 $-G_0$ 若严格介于 $-R_\perp$ 与 $R_\perp$，与余弦相交两次；若在范围外，则无交点。等号的概率为零，端点命中零也是概率零。令 $R=\sqrt{G_0^2+R_\perp^2}$。由三维标准正态的径向对称，方向在单位球上均匀；用以 $G_0$ 方向为竖直轴的球面高度坐标，宽 $dz$ 的水平环带面积是 $2\pi\,dz$，故 $G_0/R$ 在 $[-1,1]$ 上均匀。条件 $|G_0|<R_\perp$ 等价于 $|G_0/R|<1/\sqrt2$，概率为 $1/\sqrt2$。均值等于 $2/\sqrt2=\sqrt2$。

</div>

<div data-mb-solution="ch19-sol04" data-mb-for="ch19-ex04">

**解。** $C^2$ 只在用 Taylor 界和逐点密度排除非简单零点的步骤用到。若已经假设简单，删除该步骤即可：$C^1$ 仍确保在每个零点左右符号相反、根孤立，而非零端点与紧区间排除根聚集。高斯边际仍保证所有二分节点同时非零；计数单调和均值极限依原论证保留。反例可取 $x(t)=(t-\tfrac13)^2$，$0\le t\le1$。$\tfrac13$ 不等于任一二分节点；曲线唯一的零点是一个重根，所有二分采样均严格为正，故每一张网格都计为零次变号。

</div>

<div data-mb-solution="ch19-sol05" data-mb-for="ch19-ex05">

**解。** 写 $C=T(\kappa-\lambda^2)/(24\pi\sqrt\lambda)$。推论给出 $\mathbb E V(h)=\mathbb E N-C h^2+O(T h^4)$，步长减半得到 $\mathbb E V(h/2)=\mathbb E N-C h^2/4+O(T h^4/16)$。线性取 $4/3$ 与 $-1/3$ 的组合，$h^2$ 项抵消，偏差只剩 $O(T h^4)$。但该组合不保证取整数。例如在有随机高度的余弦模型上取 $T=h=1$，当 $(G_0,G_1,G_2)$ 足够靠近 $(1/2,1,0)$ 时，端点都正，中点为负，故 $V(h)=0,\ V(h/2)=2$。这是一个正概率的开条件，此时估计量等于 $8/3$，不可能是任意样本上的真根数。

</div>

## 第二十章

<div data-mb-solution="ch20-sol01" data-mb-for="ch20-ex01">

**解。** 每个坐标方差是一，不同坐标只共用 $G_0$，于是协方差与相关系数都是 $1/2$。全正事件等价于 $-G_0$ 比 $G_1,\ldots,G_d$ 每个都小。$-G_0,G_1,\ldots,G_d$ 相互独立且分布相同，最小值几乎处处唯一；按交换对称，前者成为最小值的概率为 $1/(d+1)$。独立坐标的对照概率是 $2^{-d}$。对 $d=1$ 两者相等；对 $d\ge2$，由 $2^d>d+1$ 可知前者严格更大。这也与矩形比较中的严格结论相符。

</div>

<div data-mb-solution="ch20-sol02" data-mb-for="ch20-ex02">

**解。** $X(1)=-X(0)$，所以除概率为零的 $G_1=0$ 外，两个端点不可能同为非负，$p_X(1)=0$。在 $[0,1/2]$ 上，$\cos(\pi t),\sin(\pi t)$ 均非负，因此 $G_1,G_2$ 若同为非负，整段非负；反过来看两端点，整段非负就要求 $G_1,G_2$ 非负。独立性给 $p_X(1/2)=1/4$。于是 $p_X(1)=0 < 1/16=p_X(1/2)^2$。这里滞后一整单位的协方差是 $\cos\pi=-1$，正触犯定理的假设。

</div>

<div data-mb-solution="ch20-sol03" data-mb-for="ch20-ex03">

**解。** 两个布朗增量的协方差等于它们对应时间区间的交长，这由分解为交集与互不相交的剩余时段并利用独立增量得到。除以两边的标准差积 $a$，得到 $r_X(u)=(1-u/a)_+$（$u\ge0$，$x_+=\max(x,0)$）。中心高斯有限维分布由这个只依赖时差的协方差决定，所以过程平稳。路径连续、方差为一且协方差非负，指数存在。在 $0,a,\ldots,\lfloor T/a\rfloor a$ 上，取样值是彼此不重叠的布朗增量，故是相互独立的标准正态。整段非负要求所有这些样本非负，所以 $p_X(T)\le2^{-(\lfloor T/a\rfloor+1)}$；取负对数除以 $T$ 并取极限即得所需下界。

</div>

<div data-mb-solution="ch20-sol04" data-mb-for="ch20-ex04">

**解。** 对任意有限时间网格，三个过程 $X_{\beta_2},X,X_{\beta_1}$ 的各点方差相同，跨时刻协方差按该顺序非降。使用定理 20.1 比较所有坐标非负的概率，再取稠密网格极限。由例 20.4，对 $T>0$ 得
$$
\frac{\arcsin(e^{-\beta_2T})}{\pi}
\le p_X(T)\le
\frac{\arcsin(e^{-\beta_1T})}{\pi}.
$$
取负对数使方向逆转；除以 $T$ 后两侧的极限分别是 $\beta_1$ 和 $\beta_2$，因此 $\theta_X$ 在两者之间。

</div>

<div data-mb-solution="ch20-sol05" data-mb-for="ch20-ex05">

**解。** 独立性给 $r_X(u)=(1+\cos u)/2\ge0$，且某些非零滞后相关严格小于一，所以 $X$ 并非常值过程。一个完整周期的最小值由振幅给出，是 $(G_0-\sqrt{G_1^2+G_2^2})/\sqrt2$。凡 $T\ge2\pi$，持留事件等价于 $G_0\ge\sqrt{G_1^2+G_2^2}$。令 $R=\sqrt{G_0^2+G_1^2+G_2^2}$，该事件等价于 $G_0/R\ge1/\sqrt2$，因为所需的符号非负已经包含在后一不等式中。球面高度在 $[-1,1]$ 上均匀，故
$$
p_X(T)=\frac{1-1/\sqrt2}{2}>0\quad (T\ge2\pi).
$$
这个概率最终成为常数，负对数除以 $T$ 趋于零，故 $\theta_X=0$。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**练习 21.1 解答。** 指数的 Taylor 展开是 $1-\|z\|^2/(2\ell^2)+\|z\|^4/(8\ell^4)+o(\|z\|^4)$，所以 $\lambda=\ell^{-2},\nu=\ell^{-4}$。取 $\ell=2$ 时单位面积总强度是 $1/(2\pi\sqrt3)$；对面积 $12$，总期望为 $6/(\pi\sqrt3)$，两个极值类各为 $3/(2\pi\sqrt3)$，鞍为 $3/(\pi\sqrt3)$。期望可以非整数，不代表某块实际地形上会出现非整数个峰。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**练习 21.2 解答。** 梯度与 Hessian 独立，故在梯度取零后仍可用 $A,B,C_1$ 的无条件分布。给定 $A$，行列式为正的概率是 $1-\exp(-A^2/(2\nu))$；平均得 $1-1/\sqrt3$。这个数小于 $1/2$，而峰谷合计在期望临界点数中恰占 $1/2$。原因是零梯度密度只是第一项，真正的临界点计数还将每种 Hessian 用 $|\det H|$ 加权。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**练习 21.3 解答。** 写 $\det H=(\det H)_+-(-\det H)_+$，因期望为零，两项的期望相同，都是 $2\nu/\sqrt3$。鞍对应负项，乘零梯度密度 $1/(2\pi\lambda)$，鞍点强度为 $\nu/(\pi\sqrt3\,\lambda)$。若全场乘 $c>0$，二维梯度的零点密度乘 $c^{-2}$，二维 Hessian 的绝对行列式乘 $c^2$，两因子抵消；也从路径上直接看出临界点的位置和类别完全没变。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**练习 21.4 解答。** 记 $D=\operatorname{diag}(s,t)$。区域 $B$ 内的峰逐一对应 $F$ 在 $DB$ 内的峰，后者面积为 $st|B|$，故强度乘 $st$。另有 $\nabla G=D^\mathsf T\nabla F$，零梯度密度除以 $st$；$H_G=D^\mathsf T H_F D$，行列式乘 $(st)^2$。合同变换保正负惯性，峰的指示不变，因此 Rice 积分也给同一强度乘数。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**练习 21.5 解答。** 几乎处处 $(A,B)\ne(0,0)$，写 $A=R\cos\theta,B=R\sin\theta$，$F=R\cos(x-\theta)$。梯度的第二分量恒为零，第一分量在 $x=\theta+k\pi$ 为零，所以临界集合由竖直直线组成，不是孤立点；Hessian 的第二行与列均为零。二维梯度没有二维密度，面积公式里的局部回归矩阵也不可能逆，不可以用形式上的“密度无穷乘行列式零”得到一个有限计数。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**练习 22.1 解答。** 两坐标的梯度协方差为 $G=\operatorname{diag}(\eta p^2,(1-\eta)q^2)$，故 $\sqrt{\det G}=pq\sqrt{\eta(1-\eta)}$。面积 $4\pi^2$ 下，(22.4) 给期望 $2\pi pq\sqrt{\eta(1-\eta)}\,u\phi(u)$。几乎处处两组振幅都非零，一个方向上分别有 $2p$、$2q$ 个斜率零点，其笛卡尔积给出恰好 $4pq$ 个非退化临界点。两个方向的频率增加，临界点数与两个频率的乘积增长。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**练习 22.2 解答。** $\mathbb E(\det H\mid F=x)=(x^2-1)\det G$，而 $(x\phi(x))'=(1-x^2)\phi(x)$，所以零到无穷的积分是 $[ -x\phi(x)]_{0}^{\infty}\det G=0$。在 $\pm1$ 的期望分别是 $\pm |M|\sqrt{\det G}\,\phi(1)/(2\pi)$。负数表示带符号的拓扑账：环面超阈集的连通分量、环和二维胞腔按交替符号计数，期望本来就不必非负。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**练习 22.3 解答。** 极大点 $(0,0)$ 高度 $a+b$，两个鞍 $(0,\pi),(\pi,0)$ 高度 $a-b,-a+b$，极小点 $(\pi,\pi)$ 高度 $-a-b$。高度按顺序从大到小正是这四个值。水位在最高以上时 $\chi=0$；穿过峰后为 $1$；依次穿过两个鞍后为 $0,-1$；最后越过谷后回到 $0$（全环面）。在各开区间上无需决定临界水平处如何定义闭超阈集合。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**练习 22.4 解答。** 坐标映射在修改过周期的两环面间是微分同胚，且 $F(x)\ge u$ 等价 $H(y)\ge u$，故超阈集合互为同胚。令 $D=\operatorname{diag}(a_1,a_2)$，则 $\nabla_y H=D^{-\mathsf T}\nabla_xF$，故 $G_H=D^{-\mathsf T}G_FD^{-1}$，$\sqrt{\det G_H}=\sqrt{\det G_F}/(a_1a_2)$。新环面面积是 $a_1a_2$ 倍，积恰保持不变。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**练习 22.5 解答。** 由 $\mathbf1_{\{N_{\max,u}\ge1\}}\le N_{\max,u}$，越界概率不超过 $\mathbb E N_{\max,u}$。进一步，
$$
\begin{aligned}
\big|\mathbb P(\max F>u)-\mathbb E\chi(A_u)\big|
&\le \mathbb E(N_{\max,u}-1)_+
 +\mathbb E(N_{\mathrm{sad},u}+N_{\min,u}).
\end{aligned}
$$
第一项是把“有至少一峰”的指示换成峰数时多计的量，第二项是含符号拓扑数与峰数的差的上界。后一项已由 (22.5) 控制，前一项涉及两处或更多峰同时过线，不能由单点 Hessian 的积分自动解除。

</div>

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**习题 23.1 解。** 按式（23.3），区域内水平 $u$ 的期望是零水平的 $e^{-u^2/(2\sigma^2)}$ 倍；反向比为 $e^{u^2/(2\sigma^2)}$，两者都有限且分母正。把场乘 $c>0$ 后，$(cF)^{-1}(cu)=F^{-1}(u)$，所以几何长度不变。若用公式核对，高度标准差由 $\sigma$ 变 $c\sigma$、梯度方差由 $\lambda$ 变 $c^2\lambda$，长度密度中的比 $\sqrt\lambda/\sigma$ 不变，而水平指数中的 $u/\sigma$ 也不变。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**习题 23.2 解。** 合并正余弦得振幅 $R=\sqrt{X^2+Y^2}$ 与一个相位。若 $R>|u|$，每个周期恰交水平两次，给 $2|k|$ 条长度一的竖线；若 $R<|u|$，则没有交点，等号事件概率零。$R$ 的尾为 $e^{-u^2/2}$，故长度期望为 $2|k|e^{-u^2/2}$。另一方面，$\sigma^2=1$，横向梯度方差 $(2\pi k)^2$、纵向为零；代入秩一公式恰好得到同一结果。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**习题 23.3 解。** 若 $\xi\in(u-1,u+1)$，正弦一个周期有两条竖线；开区间外无交点（两个端点无概率）。所以期望为 $2[\Phi(u+1)-\Phi(u-1)]$，$\Phi$ 是标准高斯分布函数。式（23.2）中，梯度是确定向量 $(2\pi\cos2\pi x,0)$；变化的是高度的均值，密度为 $\varphi(u-\sin2\pi x)$。在正弦一个周期分两段单调行程，令 $s=\sin2\pi x$ 并用绝对 Jacobian，每段都贡献 $\int_{-1}^{1}\varphi(u-s)\,ds$。两倍积分同于直接答案。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**习题 23.4 解。** 各方向的高斯对独立；高度方差为 $(1+1)/2=1$。梯度两项分别有方差 $(2\pi)^2/2=2\pi^2$、$(4\pi)^2/2=8\pi^2$，交叉协方差为零。令 $g(\phi)=2\pi^2\cos^2\phi+8\pi^2\sin^2\phi$，则 $\sqrt g\ge\sqrt 2\pi$，在正测度角域严格大。其角平均又由严格凹性小于 $\sqrt{\operatorname{Avg}g}=\sqrt5\,\pi$，因为 $g$ 不恒定。乘式（23.3）在 $u=0$、$\sigma=1$ 的因子 $1/2$ 及单位面积，得 $\pi/\sqrt2<\mathbb E L_0<\pi\sqrt5/2$。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**习题 23.5 解。** 对 $u>0$，唯一可能的解是 $x=\log(u/\xi)$，它落在 $(0,1)$ 当且仅当 $u/e<\xi<u$，期望计数为 $\Phi(u)-\Phi(u/e)$。在给定 $F(x)=u$ 时，导数 $F'(x)=F(x)$，所以导数模为 $u$。高度的标准差为 $e^x$，点态密度为 $e^{-x}\varphi(u e^{-x})$；将 $t=u e^{-x}$ 代入 $\int_0^1u e^{-x}\varphi(ue^{-x})\,dx$，恰为 $\int_{u/e}^{u}\varphi(t)\,dt$，与直接计数一致。

</div>

## 第二十四章

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**习题 24.1 解。** 一次球谐就是三坐标；它们彼此正交且平方积分均为 $4\pi/3$，式（24.1）的归一化恰将它们还原为三个坐标，因此是 $a\cdot x$。给定 $R>|u|$，沿 $a/R$ 的高度为 $u/R$，小圆长度为 $2\pi\sqrt{1-u^2/R^2}$；$R<|u|$ 时无交。$R$ 的密度为 $\sqrt{2/\pi}\,r^2e^{-r^2/2}$，故期望除以 $2\pi$ 是
$$
\sqrt{2/\pi}\int_{|u|}^\infty r\sqrt{r^2-u^2}\,e^{-r^2/2}\,dr
=e^{-u^2/2}\sqrt{2/\pi}\int_0^\infty s^2e^{-s^2/2}\,ds=e^{-u^2/2}.
$$
第二步用了 $s=\sqrt{r^2-u^2}$，后一积分正好是半径密度的归一化。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**习题 24.2 解。** $\ell=2$ 给 $\lambda=2\cdot3/2=3$，所以零线总期望 $2\pi\sqrt3$。将整球等比放大 $R$，同一等高集的长度放大 $R$，故为 $2\pi R\sqrt3$。由密度复算，拉回的高度方差仍是一；弧长方向求导多除以 $R$，各方向梯度的方差变为 $3/R^2$。密度于是变为 $\sqrt3/(2R)$，乘面积 $4\pi R^2$，也得上述答案。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**习题 24.3 解。** 设 $d=v_3$。在平面 $v^\perp$ 上，线性读数 $x_3=x\cdot e_3$ 沿单位圆的极值为 $\pm\|P_{v^\perp}e_3\|=\pm\sqrt{1-d^2}$。当 $|c|<\sqrt{1-d^2}$，恰有两交点；严格反向时无交，等号零概率。球面均匀法向的 $d$ 在 $[-1,1]$ 均匀（纬向薄带面积是 $2\pi\,dd$），所以两交点概率为 $\sqrt{1-c^2}$，平均数 $2\sqrt{1-c^2}$。小圆长度正是 $2\pi\sqrt{1-c^2}$，与式（24.3）相符。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**习题 24.4 解。** 奇数次齐次多项式在对径点反号；在圈上若有一点非零，则它和对径点异号，连接它们的两条半圆各有一个零点。限制到大圆时，各笛卡尔坐标是 $\cos t,\sin t$ 的线性组合，故函数为最高频率至多 $\ell$ 的三角多项式。乘 $e^{i\ell t}$ 后它变成 $e^{it}$ 的次数至多 $2\ell$ 的普通多项式，非零时至多有 $2\ell$ 个不同根。对某固定大圆，恒零概率为零，因为圈上任一点的高度是非退化高斯。$2\sqrt{\ell(\ell+1)/2}$ 在 $[2,2\ell]$，因 $\ell\ge1$；$\ell=1$ 时对一般大圆正好有两点且同时达到两个端点。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**习题 24.5 解。** 球帽面积 $\int_0^{2\pi}\int_0^\vartheta\sin t\,dt\,d\phi=2\pi(1-\cos\vartheta)$，所以期望长度为 $\pi(1-\cos\vartheta)\sqrt{\ell(\ell+1)/2}\,e^{-u^2/2}$。球帽边界在球面面积下是零集；式（24.2）用该边界作 $D$，给边界上的等高线期望长度为零。这里并未断言没有边界交点，只说计入这些点不会增加期望的一维长度。

</div>

## 第二十五章

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**25.1。** 给定 $R>0$，在 $-R<u<R$ 时超阈域是一个球帽，欧拉示性数为一；$u>R$ 时空，$u<-R$ 时为全球、示性数为二。固定 $u$ 遇到等号的概率为零。若 $u\ge0$，期望为 $\Pr(R>u)$。标准三维高斯经球坐标换元，$R$ 的密度为 $2r^2\varphi(r)$（$r>0$），故
$$
\Pr(R>u)=2\int_u^\infty r^2\varphi(r)\,dr
=2\bar\Phi(u)+2u\varphi(u).
$$
若 $u<0$，期望为 $2-\Pr(R>-u)$，代入同一个尾公式，用 $\bar\Phi(-u)=1-\bar\Phi(u)$ 和 $\varphi(-u)=\varphi(u)$，得到相同表达式。$\ell=1$ 的 $\lambda=1$，正好是（25.3）。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**25.2。** 取新坐标向量 $e_1'=\cos\theta\,e_1+\sin\theta\,e_2$、$e_2'=-\sin\theta\,e_1+\cos\theta\,e_2$。对无迹对称矩阵作坐标变换，得到
$$
\binom{A'}{B'}
=\begin{pmatrix}\cos(2\theta)&\sin(2\theta)\\-\sin(2\theta)&\cos(2\theta)\end{pmatrix}
\binom{A}{B}.
$$
当 $\theta=\pi/2$，两分量同时反号而高度不变，故与高度的两个协方差皆零。联合高斯性给独立。当 $\theta=\pi/4$，$(A,B)$ 变为 $(B,-A)$，所以 $\mathbb E A^2=\mathbb E B^2$，$\mathbb E AB=-\mathbb E AB$，即交叉协方差为零。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**25.3。** 此时 $\lambda=3$，两方差各为 $3$，因此 $\mathbb E[\det H\mid F=z,V=0]=9z^2-6$，无条件平均为 $9\cdot1-6=3$。条件平均矩阵是 $-3z I_2$，其行列式为 $9z^2$，会多算 $6$。若直接取无条件平均矩阵，因中心化它等于零，其行列式则会把正确的平均 $3$ 丢掉。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**25.4。** 几乎必然零是正则水平，集合 $\{F=0\}$ 为若干光滑闭圈的并（或空集），其欧拉示性数为零。令 $A=\{F\ge0\}$、$B=\{F\le0\}$，则 $A\cup B$ 是整个球、$A\cap B$ 是零集合。欧拉示性数的粘合公式给 $\chi(A)+\chi(B)=2$；而 $F,-F$ 同分布，两个期望相等，故各为一。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**25.5。** 两个阈值的 $\varphi$ 乘积项正负抵消，而 $\bar\Phi(u)+\bar\Phi(-u)=1$，所以总和为二。取 $\ell=3$ 则 $\lambda=6$，在 $u=-1$ 得 $2\bar\Phi(-1)-12\varphi(1)<0$，因为 $\bar\Phi(-1)<1$ 且 $\varphi(1)=1/\sqrt{2\pi e}>1/6$。欧拉示性数记录连通块与孔洞的代数组合，例如一个球面域若是球面去掉三个不交的开圆盘，示性数为 $-1$。因此其期望可为负，不能解释成概率。

</div>

## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**26.1。** 由非负变量尾积分，
$$
\mathbb E(R-x)_+=\int_0^\infty \Pr(R>x+t)\,dt
=\int_0^\infty e^{-(x+t)/\gamma}\,dt=\gamma e^{-x/\gamma}.
$$
恒等式 $(x-R)_+-(R-x)_+=x-R$ 的期望为 $x-\gamma$，将第一式加过去即得第二式。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**26.2。** 沿 $e_i$ 朝 $e_j$ 的大圆为 $x(t)=\cos t\,e_i+\sin t\,e_j$，高度等于 $\mu_i\cos^2 t+\mu_j\sin^2 t$，二阶导数在零为 $2(\mu_j-\mu_i)$。沿两个互相正交的特征向量方向，Hessian 的交叉项为零（在该切平面上它是 $2(M-\mu_i I)$ 的限制）。故在 $\pm e_3$ 两个导数都负、在 $\pm e_1$ 都正、在 $\pm e_2$ 一正一负，分别是两个峰、两个谷、两个鞍。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**26.3。** 由（26.3）和对称性，正高度鞍的期望数为 $S/2$。按期望计数归一后，高度是均值零的高斯，二阶矩为 $\sigma_*^2=(\lambda-1)/(3\lambda-1)$。$\ell=2$ 时 $\lambda=3$，得 $S=2$，正高度鞍的期望数为一，归一高度二阶矩为 $1/4$。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**26.4。** $S/\lambda=2(1-1/\lambda)\sqrt{(\lambda-1)/(3\lambda-1)}\to2/\sqrt3$。总数期望按（26.2）是 $2+2S$，除以 $\lambda$ 后趋于 $4/\sqrt3$。峰谷合在一起的期望数比鞍只多两个；因此期望数之比 $S/(2+2S)\to1/2$。这不证明单次样本的鞍点比例收敛。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**26.5。** 峰的高度须为正，故在 $z\ge u\ge0$ 对（26.1）的第二项乘 $(2/\lambda)\varphi(z)$ 积分。用 $\int_u^\infty z^2\varphi(z)\,dz=u\varphi(u)+\bar\Phi(u)$、$\lambda^2-\gamma=\lambda$，并把含指数一项按（26.3）换成高斯尾，得到
$$
\mathbb E N_{\rm m}([u,\infty))
=2\lambda u\varphi(u)+2\bar\Phi(u)+S\bar\Phi(u/\sigma_*).
$$
阈上没有谷，阈上鞍的期望恰为最后一项，故按带符号计数相减还原（25.3）。

</div>

## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

一维重叠是 $(a-|z|)_+$，所以有符号差的密度为 $(a-|z|)_+/a^2$。取绝对值把正负折叠，对 $0<r<a$ 的密度为 $2(a-r)/a^2$。因此
$$
\mathbb E R=\frac{2}{a^2}\int_0^a r(a-r)\,dr=\frac a3,\qquad
\mathbb E R^2=\frac{2}{a^2}\int_0^a r^2(a-r)\,dr=\frac{a^2}{6}.
$$
后式也等于两倍单个均匀点的方差 $a^2/12$，与正文的独立交叉项核对一致。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

$G(0)=\pi a^2$，而 $G'(s)=-\sqrt{4a^2-s^2}$，故 $G(s)=\pi a^2-2as+O(s^3)$（$a>0$ 固定）。代入密度并从零积分到 $r$，
$$
\mathbb P(R\le r)=\frac{r^2}{a^2}-\frac{4r^3}{3\pi a^3}+O(r^5).
$$
(27.3) 在二维取 $\kappa_2=\pi,\ \kappa_1=2,\ V=\pi a^2,\ S(K)=2\pi a$，得相同的 $r^2$ 系数 $1/a^2$ 与 $r^3$ 系数 $-4/(3\pi a^3)$。圆的更高阶光滑性给了这里比一般公式更尖的余项。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

在 $x^2+y^2\le r^2$ 且 $r\le\min(a,b)$ 时，两正部可去掉，重叠就是 $(a-|x|)(b-|y|)$。圆内 $\int |x|\,dxdy=\int |y|\,dxdy=4r^3/3$，例如在第一象限先沿 $y$ 积分，得 $4\int_0^r x\sqrt{r^2-x^2}\,dx$。相同做法给 $\int |xy|\,dxdy=r^4/2$。因此
$$
\mathbb P(R\le r)
=\frac{\pi ab\,r^2-\frac43(a+b)r^3+r^4/2}{a^2b^2}.
$$
这个矩形没有满足正文定理的光滑边界假设，但这里直接积分说明角点不妨碍它的前两阶恰好也符合面积、周长公式。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

令 $U$ 在单位圆盘均匀，$X=(aU_1,bU_2)$ 通过常数 Jacobian 成为椭圆上的均匀点。因对称性 $\mathbb E U=0$，且 $\mathbb E U_1^2=\mathbb E U_2^2=\frac12\mathbb E\|U\|^2=1/4$。所以 $\mathbb E\|X\|^2=(a^2+b^2)/4$，均方距离为 $(a^2+b^2)/2$。当 $a=b$ 时回到圆盘的 $a^2$。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

写 $d=2a-s$，重叠面积为 $\int_0^d\sqrt{4au-u^2}\,du$，首项 $(4/3)\sqrt a\,d^{3/2}$。所以密度
$$
f_R(2a-d)\sim \frac{16}{3\pi a^{5/2}}\,d^{3/2}.
$$
对 $0<d<\varepsilon$ 积分，尾概率首项为 $32\varepsilon^{5/2}/(15\pi a^{5/2})$。先将两个几何片的差写成一份正积分，避免了在 $s$ 接近直径时展开两项大小相近的表达式。

</div>

## 第二十八章

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

$W=R/2$ 的条件密度为 $6w(1-w)$，关于 $1/2$ 对称，所以 $R>1$ 的条件概率为 $1/2$。二阶矩为 $\int_0^1 6w^3(1-w)\,dw=3/10$，故 $\mathbb E[R^2\mid L=2]=4(3/10)=6/5$。若再给定 $R=1$，沿有向弦从起始端量的起点位置在 $[0,1]$ 均匀；再往前一步长度一的位置就是另一个点。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

直接命中圆盘的带符号偏移在 $[-a,a]$ 上均匀。设其与 $a$ 的绝对值之比为 $u$，则 $u$ 在 $[0,1]$ 均匀，弦长 $L=2a\sqrt{1-u^2}$。所以
$$
\mathbb E_\mu L^4=16a^4\int_0^1(1-u^2)^2\,du=\frac{128a^4}{15}.
$$
第四章给 $\mathbb E_\mu L^3=3(\pi a^2)^2/(2\pi a)=3\pi a^3/2$。由 (28.3) 取 $d=2,q=1$，前置因子是 $1/2$，所以
$$
\mathbb E R=\frac12\frac{128a^4/15}{3\pi a^3/2}=\frac{128a}{45\pi}.
$$
与用整个圆盘重叠函数直接积分的结果一致。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

给定方向和偏移，把均匀内点沿所在线积分，单点律相对于命中律正比于 $L$。两点律相对于单点律因此正比于 $L^d$。在单点律下，$L^d$ 与 $\mathbf1_{\{L>t\}}$ 同为递增函数，协方差非负：取两份独立的弦长，两个差函数值的乘积非负，取期望并除二就是协方差。所以增加这层权重不会减小尾概率。题给平面两点分布的例子中，单点权重比是 $1:2$，取长弦概率为 $2/3$；两点权重比变成 $1^3:2^3=1:8$，概率为 $8/9$。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

$A=\operatorname{diag}(2,1)$。沿长轴 $\|A^{-1}v\|=1/2$，沿短轴为一。方向密度的公共因子 $1/|\det A|$ 消掉，所以长、短轴密度比是四。长度的条件均值则分别是单位盘两点平均距离的两倍和一倍，比为二。两个比值不相同，分别来自方向空间的二维密度归一化以及沿线长度的一次缩放。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

对 $q>0$，由 $\operatorname{Beta}(d,2)$ 密度在零处的幂次，$W^{-q}$ 的期望有限恰当 $q<d$；$L$ 与 $W$ 独立且 $L$ 正、有限，所以 $q\ge d$ 时乘上 $L^{-q}$ 后依旧发散。$q<d$ 时，(28.3) 的弦矩指数 $d-q+1>1$，且弦长有界，故有限。圆盘在直接命中律下 $\mathbb E_\mu L^2=4a^2(1-1/3)=8a^2/3$。取 (28.3) 的矩指数为 $-1$，得到
$$
\mathbb E R^{-1}=3\frac{8a^2/3}{3\pi a^3/2}=\frac{16}{3\pi a}.
$$
同一圆盘的 $\mathbb E R^{-2}$ 则发散，不能直接越过零附近的临界幂。

</div>

## 第二十九章　随机三角形的面积与 Sylvester 四点问题

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

用以 $u,v$ 为列的线性映射把单位正方形送到平行四边形，再加适当平移。平均面积为 $\tfrac{11}{144}|\det(u,v)|$，四点凸位置概率为 $25/36$，因为可逆仿射映射不改变哪个点是凸包顶点。题给行列式为 $2\cdot3-1\cdot(-1)=7$，平均面积为 $77/144$，概率仍为 $25/36$。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

给定两个极值后，有序密度中依赖中间横坐标的部分只是 $h(x_{\rm M})$，变成 $\tau$ 后还有与 $\tau$ 无关的 Jacobian $D=1/2$。此时 $h(x_{\rm M})=3/4-\tau/2$，在 $\tau\in[0,1]$ 上其积分为 $1/2$。故概率密度为 $3/2-\tau$，期望为
$$
\int_0^1\tau(3/2-\tau)\,d\tau=3/4-1/3=5/12.
$$
正方形的竖直截长不变，但三角形靠左的列更长，给定两端后中点的横坐标偏左。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

端点密度是 $6(x_{\rm R}-x_{\rm L})$。当 $D=w$，横坐标较小的端点可在 $0$ 到 $1-w$ 中变化，因此 $D$ 的密度为 $6w(1-w)$，$0<w<1$。积分得分布函数 $3w^2-2w^3$，它在区间外分别延为零或一。二阶矩为 $6(1/4-1/5)=3/10$，一阶矩为 $6(1/3-1/4)=1/2$。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

四点几乎处处无三点共线，故 $N=3+B$，其中 $B$ 是参数 $p_4(K)$ 的 Bernoulli 变量。平行四边形内，$\mathbb E N=3+25/36=133/36$，方差 $25\cdot11/36^2=275/1296$；指定第一点为内点的概率是 $(1-p_4)/4=11/144$。在三角形内，$\mathbb E N=11/3$，方差 $2/9$，指定内点概率 $1/12$。这里只有互斥性与交换性，不能把四个“指定点为内点”事件当成独立。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

写另两点为 $(U_1,V_1),(U_2,V_2)$，则两个乘积 $P=U_1V_2,Q=U_2V_1$ 相互独立且同分布，面积为 $|P-Q|/2$。对 $0<t<1$，按第一个乘数积分得 $F(t)=t+\int_t^1 t/s\,ds=t(1-\log t)$；乘积均值为 $1/4$。因此
$$
\begin{aligned}
\mathbb E\min(P,Q)&=\int_0^1(1-F(t))^2\,dt\\
&=1-2\cdot\tfrac34+\left(\tfrac13+\tfrac29+\tfrac2{27}\right)=\tfrac7{54}.
\end{aligned}
$$
其中 $\int_0^1t^2(-\log t)\,dt=1/9$、$\int_0^1t^2(\log t)^2\,dt=2/27$ 可由分部积分得出。于是平均面积是 $\tfrac14-\tfrac7{54}=\tfrac{13}{108}$，不同于三个随机点的 $11/144$；把一个点固定在边界的角上，改变了原本的均匀抽样。

</div>

## 第三十章　圆盘随机三角形与面积平方的协方差公式

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

把单位圆盘放大 $R$ 倍，面积变量乘 $R^2$，所以
$$
\operatorname{Var}(A)=R^4\left(\frac3{32}-\frac{1225}{2304\pi^2}\right).
$$
平均面积与圆盘面积之比是 $35/(48\pi^2)$，由（29.3）得四点凸位置概率 $1-35/(12\pi^2)$。非奇异仿射变换送均匀分布到均匀分布，并保持凸包顶点关系，故拉成任意非退化椭圆，这一概率不变。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

正方形的坐标独立，均值各 $1/2$，方差各 $1/12$，所以 $\Sigma_\square=I_2/12$，$\mathbb E A_\square^2=1/96$。在三角形中，横坐标密度 $2(1-x)$，故 $\mathbb E X=1/3,\mathbb E X^2=1/6$；给 $X=x$ 后，$Y$ 的均值为 $(1-x)/2$，故 $\mathbb E XY=1/12$。两坐标交换同分布，于是
$$
\Sigma_\triangle=\begin{pmatrix}1/18&-1/36\\-1/36&1/18\end{pmatrix},\qquad
\det\Sigma_\triangle=1/432,\qquad \mathbb E A_\triangle^2=1/288.
$$
面积归一化后，正方形的方差为 $1/96-(11/144)^2=95/20736$；三角形的归一化二阶矩为 $4/288=1/72$，减去 $(1/12)^2$ 得 $1/144$。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

另两点的半径 $R_1,R_2$ 独立，均有密度 $2r$，与各自方向独立。相对角 $\Theta$ 按 $2\pi$ 取模均匀，也与两半径独立。面积是 $A=\tfrac12 R_1R_2|\sin\Theta|$。利用 $\mathbb E R_i=2/3,\mathbb E R_i^2=1/2,\mathbb E|\sin\Theta|=2/\pi,\mathbb E\sin^2\Theta=1/2$，得
$$
\mathbb E A=\frac{4}{9\pi},\qquad \mathbb E A^2=\frac1{32}.
$$
固定的一点不是从同一个圆盘分布抽来的，扩展行列式的三行虽然仍独立，却没有同一个二阶矩矩阵，不能用（30.2）的简化。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

单位立方体的协方差是 $I_3/12$，故由（30.2）
$$
\mathbb E V_3^2=\frac{4}{3!}\left(\frac1{12}\right)^3=\frac1{2592}.
$$
沿三轴缩放使每个四面体的体积乘 $abc$，所以体积的平方期望乘 $a^2b^2c^2$，结果为 $a^2b^2c^2/2592$。用协方差 $\operatorname{diag}(a^2,b^2,c^2)/12$ 代入也能独立检验。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

离散情形三点互异的概率为 $4\cdot3\cdot2/4^3=3/8$，此时三点取自方形的三个顶点，面积为二；不互异时面积零。均值为 $3/4$，二阶矩为 $3/2$。连续方形的边长 $2\sqrt3$，所以按（29.2）平均面积为 $12\cdot11/144=11/12$，而（30.2）仍给二阶矩 $3/2$。两者的坐标方差都为一、坐标协方差为零，但平均面积不等。

</div>

## 第三十一章

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

**解 31.1。** 差 $X_1-X_0$ 服从 $N(0,2)$，其绝对值为 $V_1$。对标准正态 $G$，积分 $2\int_0^\infty x e^{-x^2/2}dx/\sqrt{2\pi}$ 得 $\mathbb E|G|=\sqrt{2/\pi}$，二阶矩为一；缩放 $\sqrt2$ 后得到 $2/\sqrt\pi$ 和二。由 (31.2)，$V_1\stackrel{\rm law}{=}\sqrt2\chi_1$，得到相同两式。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

**解 31.2。** 分解为 $V_2\stackrel{\rm law}{=}(\sqrt3/2)\chi_1\chi_2$。两因子的一阶矩分别为 $\sqrt{2/\pi}$ 和 $\sqrt{\pi/2}$，而二阶矩分别为一和二。因此 $\mathbb EV_2=\sqrt3/2$，$\mathbb EV_2^2=3/2$，方差为 $3/2-3/4=3/4$。$\sqrt3$ 来自共同顶点造成的差分协方差行列式，$1/2$ 是由平行四边形面积换算成三角形面积。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

**解 31.3。** $\det\Sigma=4\cdot1-1^2=3$，故仿射变换将上题的面积乘 $\sqrt3$。于是均值为 $3/2$，二阶矩为 $3(3/2)=9/2$。共同均值给所有点同一个平移，不影响面积。投影到第一坐标轴后，三点都在同一条直线上，二维面积恒为零，尽管沿该轴的点还具有非零方差。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

**解 31.4。** $\mathbb E\chi_k^2=k$、$\mathbb E\chi_k^4=k(k+2)$（两次 Gamma 递推）。常数缩放在比分子的四次方和分母的平方中消去，所以
$$
\frac{\mathbb EV_d^4}{(\mathbb EV_d^2)^2}
=\prod_{k=1}^d\frac{k+2}{k}
=\frac{(d+1)(d+2)}2 .
$$
这里利用了独立卡分布分解和每个卡变量的四阶矩。协方差一般只给上一章的二阶矩恒等式，甚至不足以保证四阶矩有限。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

**解 31.5。** 边矩阵有 $d$ 行、$k$ 列，行内协方差为 $C=I_k+\mathbf1\mathbf1^{\mathsf T}$。将它右乘 $C^{-1/2}$ 后得到独立标准高斯元素的长方阵，其列张成的平行体体积由 Gram 行列式平方根给出。还原原边矩阵时，体积乘 $\sqrt{\det C}=\sqrt{k+1}$；再除以 $k!$ 得单纯形。列正交化的独立余长依次服从 $\chi_d,\chi_{d-1},\ldots,\chi_{d-k+1}$，所以内禀体积分布为 $\frac{\sqrt{k+1}}{k!}\prod_{j=d-k+1}^d\chi_j$。最小自由度给最严格的负幂积分条件，恰在 $s>-(d-k+1)$ 时有有限的 $s$ 阶矩。

</div>

## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

**解 32.1。** $\psi_1(1)=\sum_{j\ge1}j^{-2}=\pi^2/6$；而 $\psi_1(1/2)=4\sum_{j\ge0}(2j+1)^{-2}=4(\pi^2/6-\pi^2/24)=\pi^2/2$。故 (32.4) 给 $\operatorname{Var}(L_2)=\frac14(\pi^2/2+\pi^2/6)=\pi^2/6$。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

**解 32.2。** 用首项加积分控制 (32.2) 的四次倒数和，得到 $\psi_3(k/2)=O(k^{-3})$，所以四阶累积量是 $O(k^{-3})$。另一方面，方差为 $1/(2k)+O(k^{-2})$，三倍方差平方为 $3/(4k^2)+O(k^{-3})$，它才是中心四阶矩的主导项。故中心四阶矩为 $O(k^{-2})$，而 $\sum_{k\ge n}k^{-2}=O(1/n)$。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

**解 32.3。** 按仿射缩放，带协方差的对数体积在分布上等于 $L_d+\frac12\log\det\Sigma_d$。只要 $\Sigma_d$ 正定，这项是确定平移，不改方差，故用 $m_d+\frac12\log\det\Sigma_d$ 中心化即可，甚至不要求这些行列式有共同上下界。若协方差奇异，原样本落在一个真仿射子空间中，$d$ 维体积恒为零，实数值的对数不再存在。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

**解 32.4。** 由一阶矩公式，
$$
\mathbb EV_d\sqrt{d!}=\frac{\sqrt{d+1}\,2^{d/2}\Gamma((d+1)/2)}{\sqrt\pi\sqrt{d!}} .
$$
Stirling 公式给 $2^{d/2}\Gamma((d+1)/2)\sim\sqrt{2\pi}\,d^{d/2}e^{-d/2}$，其中将 $(d+1)^{d/2}$ 换成 $d^{d/2}$ 的极限因子 $e^{1/2}$ 与指数中的 $e^{-1/2}$ 抵消。又有 $\sqrt{d!}\sim(2\pi d)^{1/4}d^{d/2}e^{-d/2}$。相除得到 $(2/\pi)^{1/4}d^{1/4}$。取对数并结合定理 32.1 的均值估计，得 $\log\mathbb EV_d-\mathbb E\log V_d=\frac14\log d+O(1)$。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

**解 32.5。** 写 $j_0=d-k_d+1$。去除确定性前因子的对数后，中心化体积对数是 $Z_{j_0}-\mathbb EZ_{j_0},\ldots,Z_d-\mathbb EZ_d$ 的独立和。由 (32.3)，方差为 $\frac12\sum_{j=j_0}^d j^{-1}+O(\sum_{j=j_0}^d j^{-2})$。因为 $j_0/d\to1-\rho>0$，后一项趋于零，前一项由 Riemann 和趋于 $v_\rho=-\frac12\log(1-\rho)>0$。四阶矩之和为 $O(\sum_{j=j_0}^d j^{-2})=O(1/d)$，除以方差平方仍趋于零。Lyapunov 定理因此给中心化体积对数收敛到 $N(0,v_\rho)$；若要标准正态，仅除以 $\sqrt{v_\rho}$ 即可。这一次只保留了自由度与 $d$ 同阶的因子，相应的调和和趋于有限常数。

</div>

## 第三十三章

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

**解 33.1。** 一般位置下 $R(4,3)=2(1+3+3)=14$，总符号数是 $16$，成功的概率为 $14/16=7/8$。若 $n\le d$，求和上限 $d-1$ 覆盖二项系数从零到 $n-1$ 的全部非零项，所以 $R(n,d)=2\cdot2^{n-1}=2^n$，恰等于所有可能符号串数。也可以从法向线性独立推出任意指定的 $n$ 个非零内积可同时实现。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

**解 33.2。** 四个格的面积是 $1/3,1/3,1/6,1/6$。等概率选四格时平均面积为 $1/4$。方向选格时两类格分别以概率 $2/3$、$1/3$ 被选中，所以平均为 $(2/3)(1/3)+(1/3)(1/6)=5/18$。也可直接求面积平方和 $2(1/3)^2+2(1/6)^2$。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

**解 33.3。** 单张超平面分开这两个方向的概率是 $1/3$。四张都未分开时两者同格，概率 $(2/3)^4=16/81$。只有一张分开是二项计数，概率 $\binom41(1/3)(2/3)^3=32/81$。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

**解 33.4。** 三对的夹角均为 $\pi/2$，故单张下同号的概率为 $1-(3\pi/2)/(2\pi)=1/4$，$n$ 张下同格的概率为 $4^{-n}$。另一种核对是把三个正交方向作为法向坐标轴。均匀法向在这三个坐标上独立翻号不改变分布，边界为零概率，八个符号串等概率；全正和全负恰有两个，故单张同号概率也为 $1/4$。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

**解 33.5。** 由 (33.2) 取 $\varphi(x)=x$ 得 $\mathbb EV_{\!0}=R\,\mathbb EV_{\rm typ}^2$，而 $\mathbb EV_{\rm typ}=1/R$。所以 $\operatorname{Var}(V_{\rm typ})=\mathbb EV_{\!0}/R-1/R^2$。给定排列，$\sum_i A_i^2\ge(\sum_i A_i)^2/R=1/R$，等号恰在所有格面积相同。故平均后达到 $1/R$ 当且仅当几乎每个划分的全部格面积都相同。

</div>

## 第三十四章

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

**解 34.1。** 将第一条有标签的直线置为射影角原点，第二条直线与它的有向角差除以 $\pi$ 后是均匀变量 $U\in(0,1)$。两个射影间隔是 $U,1-U$，完整圆周上各给两格。均匀选格的二倍面积在两间隔中等概率选一，故仍均匀，密度是一。按方向选格时长度偏倚把密度乘以 $2u$，变成 $2u$。若以随机方向所在的间隔开头，起点本身已经受长度偏倚，不再是均匀间隔的采样。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

**解 34.2。** 若 $n\ge2$，$\operatorname{Beta}(1,n-1)$ 的均值是 $1/n$、方差是 $(n-1)/(n^2(n+1))$，$\operatorname{Beta}(2,n-1)$ 的均值是 $2/(n+1)$。将变量除以二，故两个均值分别为 $1/(2n),1/(n+1)$，典型格面积方差为 $(n-1)/(4n^2(n+1))$。$n=1$ 时两种面积均为 $1/2$，方差为零，数值公式仍成立。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

**解 34.3。** $c_3=(\int_0^\pi\sin\theta\,d\theta)^{-1}=1/2$。由 (34.2)，$n^2\mathbb EV_0\to (1/2)\pi^2\Gamma(2)=\pi^2/2$。同时 $R(n,3)=n^2-n+2$，故 $n^2\mathbb EV_{\rm typ}\to1$，比值趋于 $\pi^2/2$。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

**解 34.4。** 在 (34.1) 取 $n=1$。密度满足 $f(\pi-\theta)=f(\theta)$，故 $\Theta$ 与 $\pi-\Theta$ 同分布，$\mathbb E\Theta=\pi/2$。所以积分为 $1-\mathbb E\Theta/\pi=1/2$。这没有借用几何上单张超平面切成两个半球的事实。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

**解 34.5。** 记 $u\in[0,1]$。由典型格密度积分到一，得尾概率 $(1-u)^{n-1}$。另一密度 $n(n-1)u(1-u)^{n-2}$ 的尾函数是 $(1-u)^{n-1}(1+(n-1)u)$：它在一处为零，且导数等于负的该密度。代 $u=t/n$，两个尾函数分别趋于 $e^{-t}$、$e^{-t}(1+t)$，包络区间为 $t\ge0$。这分别是速率一的指数与形状二、速率一的 Gamma 尾概率，所以 $2nV_{\rm typ},2nV_0$ 收敛于相应分布。

</div>

## 第三十五章

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

**解 35.1。** 子空间作为凸锥只有它自己一个非空面，所以 $v_k=1$，其余为零。极锥就是正交补；标准高斯在两个空间中的分量独立，故 $(X,Y)$ 是独立的 $\chi_k^2,\chi_{d-k}^2$。$k=0,d$ 时零维分量按常量零理解。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

**解 35.2。** 每张 $k$ 维面由固定的 $k$ 个坐标轴张成，要求这些坐标非负；相应法锥要求剩下 $d-k$ 个坐标非正。两角为 $2^{-k}$ 与 $2^{-(d-k)}$，故每面对 (35.2) 贡献 $2^{-d}$。共 $\binom dk$ 张面，得 $v_k=2^{-d}\binom dk$。等价地，$V_C$ 数高斯独立坐标中的正值。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

**解 35.3。** $G_1>0$ 时落在射线相对内部，$G_1<0$ 时落在零点；概率均为 $1/2$。在 $V_C=0$ 时，极锥投影就是 $G$，而 $G_1<0$ 只限制方向、没有削减高斯整体半径，因此 $Y\sim\chi_d^2$。也可直接用 $G_1$ 的符号与平方独立，其余坐标不受条件影响。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

**解 35.4。** 当 $0<\theta<\pi$ 时，每张一维面是它所张成直线中的半射线，对应法锥是正交直线中的外向半射线。两个独立的一维高斯事件各概率 $1/2$，乘积为 $1/4$；两条边合计 $1/2$，与 $1-\theta/(2\pi)-(\pi-\theta)/(2\pi)$ 一致。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

**解 35.5。** 平方距离在两个正交因子上可加，因此 $\Pi_{C_1\times C_2}(g_1,g_2)=(\Pi_{C_1}g_1,\Pi_{C_2}g_2)$。落到的面是相应两个面的积，维数相加；这个积确是面，且两相对内部的积是积面的相对内部。标准高斯的两个因子独立，所以面维数的和恰按两张概率表卷积。

</div>

## 第三十六章

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

**解 36.1。** 写 $u=\theta/\pi$，则 $\mathbb EV_C=1/2+u$，$\mathbb EV_C^2=1/2+2u$。相减得 $\operatorname{Var}(V_C)=1/4+u-u^2=1/2-(u-1/2)^2$。因此直角楔形处波动最大，方差为 $1/2$。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

**解 36.2。** 单坐标贡献 $Z=\max(G_i,0)^2$，对称性给 $\mathbb EZ=\tfrac12\mathbb EG_i^2=1/2$，$\mathbb EZ^2=\tfrac12\mathbb EG_i^4=3/2$，故 $\operatorname{Var}(Z)=5/4$。各坐标独立，所以 $\mathbb EX=d/2$、$\operatorname{Var}(X)=5d/4$。由 (36.1) 再减 $2\delta(C)=d$，得到 $\operatorname{Var}(V_C)=d/4$。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

**解 36.3。** $G_d>0$ 时原点投影未改动，所在面维数 $d$；$G_d<0$ 时只删掉最后一个坐标，落在维数 $d-1$ 的边界面，概率各 $1/2$。故 $\delta(C)=d-1/2$、方差为 $1/4$。上界是 $2\min(d-1/2,1/2)=1$，没有取等。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

**解 36.4。** $C\subset D$ 使 $\operatorname{dist}(x,C)\ge\operatorname{dist}(x,D)$，且 $\|\Pi_Cx\|^2=\|x\|^2-\operatorname{dist}(x,C)^2$。故逐点的投影平方长度在 $D$ 上不小，取期望得非严格不等式。若真包含，取 $x\in D\setminus C$；在 $x$ 处到 $D$ 距离为零而到闭集 $C$ 距离为正。由连续性，在一只开球上仍严格不等；标准高斯对此球质量为正，期望也严格不等。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

**解 36.5。** 对 $s>0$，Chebyshev 给
$$
\mathbb P(|V_C-\delta(C)|\ge s)
\le \min\left(1,\frac{2\min(\delta(C),d-\delta(C))}{s^2}\right).
$$
若 $\delta(C)\le M$ 一致成立，对任意 $\epsilon>0$，当 $\epsilon\sqrt d\ge2M$，事件 $V_C\ge\epsilon\sqrt d$ 包含在 $|V_C-\delta(C)|\ge\epsilon\sqrt d/2$ 内，概率至多 $8M/(\epsilon^2d)$，趋于零。

</div>


## 第三十七章

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

**解 37.1。** $d=1$ 时 $I_1=\pi$，所以 $Q_1(r)=r/\pi$，$a_1=1/\pi$。$d=2$ 时 $I_2=2$，故 $Q_2(r)=(1-\cos r)/2$，在零附近主项为 $r^2/4$，$a_2=1/4$。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

**解 37.2。** 由 $r=2\arcsin(s/2)$ 得 $r^d=s^d(1+ds^2/24+O(s^4))$，且 $r^2=s^2+O(s^4)$。因此相对二阶系数是 $d/24-d(d-1)/(6(d+2))=d(2-d)/(8(d+2))$。取 $d=2$ 为零；又 $1-\cos r=2\sin^2(r/2)=s^2/2$，所以整只球冠概率恰为 $s^2/4$。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

**解 37.3。** 固定 $Y$ 后，$X\cdot Y$ 与 $X$ 的第一坐标同分布。反射该坐标使均值为零；$d+1$ 个坐标的平方同均值，而平方和恒为一，所以第一坐标的二阶矩及方差都是 $1/(d+1)$。这不依赖所固定的 $Y$，故也是无条件方差。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

**解 37.4。** 取 $d=2$，(37.5) 给极限 $e^{-u^2/4}$（$u\ge0$）。若用弦长，帽概率在阈值 $r=u/\sqrt N$ 处恰为 $u^2/(4N)$，故 $(1-u^2/(4N))^N$ 同样趋于 $e^{-u^2/4}$。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

**解 37.5。** 写 $\omega_f(r)=\sup_{d_S(x,p)\le r}|f(x)-f(p)|$，由紧性和连续性，$\omega_f(r)\to0$。在球冠上有 $|f(x)-f(p)|\le\omega_f(r)$，故
$$
|Q_{d,f}(p,r)-f(p)Q_d(r)|\le\omega_f(r)Q_d(r).
$$
对 $r>0$ 除以 $Q_d(r)$，得到对所有中心一致的误差界。

</div>

## 第三十八章

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

**解 38.1。** 三棵树使用的样本互不相交，三事件独立；若边数为 $e_1,e_2,e_3$，概率为 $q_N^{e_1+e_2+e_3}$。对任一给定三角形，三边都短必然推出两条生成树边都短，概率至多 $q_N^2$。并集界给至多 $\binom N3q_N^2$，而 $q_N=O(N^{-2})$，故为 $O(N^{-1})$，趋于零。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

**解 38.2。** 无共点时样本独立；有共点时条件于公共点，另两样本独立，且每个球冠概率仍是 $q_N$，故联合概率为 $q_N^2$。所以两不同指示量协方差为零，精确方差是 $\binom N2 q_N(1-q_N)$。这不推出所有边一起独立。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

**解 38.3。** 弦长阈值 $u/N$ 的单边概率是 $u^2/(4N^2)$（$N$ 大到阈值不超过二时）。球冠形状仍只依赖中心与半径，森林证明照用，因而极限 Poisson 参数为 $u^2/8$。最近弦长乘 $N$ 后的尾概率趋于 $e^{-u^2/8}$。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

**解 38.4。** 由反射对称 $\int x_1\,d\sigma_d=0$，并由坐标平方和为一得 $\int x_1^2\,d\sigma_d=1/(d+1)$。故 $f$ 确实是非负概率密度，而且 $\int f^2\,d\sigma_d=1+\eta^2/(d+1)$。这个数就是指数系数的倍率。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

**解 38.5。** 期望是 $\mu_N=\binom N2 Q_d(r_N)\sim(a_du^d/2)N^{2-\alpha d}$。若 $\alpha>2/d$，由 $\mathbb P(W_N\ge1)\le\mu_N$ 得零极限。若 $\alpha<2/d$，$\mu_N\to\infty$。按练习 38.2 方差至多 $\mu_N$，故 $\mathbb P(W_N=0)\le\mu_N/\mu_N^2=1/\mu_N\to0$，即出现短边的概率趋于一。

</div>

## 第三十九章

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

**解 39.1。** $S^2$ 的归一化球冠面积 $Q_2(r)=(1-\cos r)/2$。极大 $r$ 分离集半径 $r$ 的冠覆盖、半径 $r/2$ 的开冠两两不交，所以 $2/(1-\cos r)\le K_r\le 2/(1-\cos(r/2))$。利用 $1-\cos r\sim r^2/2$，得 $(4+o(1))/r^2\le K_r\le (16+o(1))/r^2$。这只是数量级及常数区间，不断言极大网唯一或达到最优球面填充密度。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

**解 39.2。** 各空事件概率为 $(1-p)^N,(1-q)^N$，因集合不相交，同时为空概率是 $(1-p-q)^N$。故协方差 $(1-p-q)^N-[(1-p)(1-q)]^N$。$p,q\ge0$、$p+q\le1$，又 $(1-p)(1-q)=1-p-q+pq\ge1-p-q$，所以协方差非正。这里没要求两质量相同；不同密度区域的球也可这样控制。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

**解 39.3。** $q=Q_2(r_N)=r_N^2/4+O(r_N^4)$，故 $Nq=(1-\epsilon)\log N+O((\log N)^2/N)$，且 $Nq^2\to0$。于是 $(1-q)^N=N^{-(1-\epsilon)}(1+o(1))$。极大 $2r_N$ 分离网的冠数 $K\ge1/Q_2(2r_N)\ge c_1N/\log N$。期望 $K(1-q)^N\ge c_2 N^\epsilon/\log N$，尤其充分大 $N$ 时也至少为 $c_2N^{\epsilon/2}/\log N$，趋于无穷。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

**解 39.4。** 记 $g(N)=N/\log N$，充分大时递增。在 $N_k\le N\le N_{k+1}$，有 $R_{N_{k+1}}\le R_N\le R_{N_k}$，所以 $a_d g(N_k)R_{N_{k+1}}^d\le a_dg(N)R_N^d\le a_dg(N_{k+1})R_{N_k}^d$。左端等于 $[g(N_k)/g(N_{k+1})]\cdot[a_dg(N_{k+1})R_{N_{k+1}}^d]$，在子序列概率一的收敛事件上趋向 $1/b$；右端同理趋向 $b$。取上下极限得到全序列的夹逼。再取趋向一的可数 $b$ 值可恢复极限一。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

**解 39.5。** 单位三维欧氏球体积为 $4\pi/3$，单位 $S^3$ 的面积 $2\pi^2$，故 $a_3=2/(3\pi)$（也可由 $I_3=\pi/2$ 得到）。所以 $2NR_N^3/(3\pi\log N)\to1$ 几乎处处，即 $R_N/[(3\pi/2)(\log N/N)]^{1/3}\to1$。由矩收敛结论，$\mathbb ER_N\sim[(3\pi/2)(\log N/N)]^{1/3}$。

</div>

## 第四十章

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

**解 40.1。** 均匀采样相对于未归一化体积的密度为 $f=1/V_0$，所以 $\kappa_d N R_N^d/(V_0\log N)\to1$。方平坦环面维 $d=2$、体积 $L^2$、$\kappa_2=\pi$，故覆盖半径主项为 $L\sqrt{\log N/(\pi N)}$，几乎处处归一化比值趋一。这里环面没有正方形边界，不能套用有边界区域的边缘空球尺度。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

**解 40.2。** 归一化密度的最小值为 $1/2$，所以 (40.5) 给半径主项 $2\sqrt{2\log N/N}$，相对均匀的 $2\sqrt{\log N/N}$ 放大 $\sqrt2$。另一方面，最近点对的指数系数乘 $\int(1+x_1/2)^2d\sigma_2=1+(1/4)(1/3)=13/12$，因为一次坐标平均零、平方平均 $1/3$。两种倍率不同，前者由最小密度决定，后者由密度平方的整体平均决定。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

**解 40.3。** $d=1,a_1=1/\pi$，在 $p=-e_1$ 附近采样密度 $1-\cos\theta$，由两侧圆弧积分 $Q(p,r)=(r-\sin r)/\pi\sim r^3/(6\pi)$。因此 $\mathbb P(N^{1/3}D_N(p)>t)=(1-Q(p,t N^{-1/3}))^N\to e^{-t^3/(6\pi)}$。覆盖半径 $R_N$ 是对所有可能中心的最大值，只知道 $R_N\ge D_N(p)$，其他中心可产生更大的空弧，故这个单中心极限仅给尺度下界及相应尾概率下界，不能直接当作 $R_N$ 的分布。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

**解 40.4。** 若 $f$ 在开球 $B(x,r)$ 内恒零，则该球质量零；对可数的全部样本取交集，概率一地无一落入此球。因此每个 $N$ 都有 $\min_i d(x,X_i)\ge r$，且 $R_N\ge r>0$。若仅在一点为零，其余点正且连续，则任意非空开球质量正，支撑全 $M$，所以由有限网的最终命中论证 $R_N\to0$ 几乎处处；但因最小值为零，(40.4) 又给 $N R_N^d/\log N\to+\infty$，排除了正密度那一速度。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

**解 40.5。** 单位圆周长 $2\pi$，按圆周排序后的 $N$ 个间隔长度和为 $2\pi$（重复点可给零间隔），最大间隔至少为 $2\pi/N$。任一间隔中点到最近选点的测地距离恰为该间隔长度的一半，这是覆盖半径的最大可能位置。因此覆盖半径至少 $\pi/N$；等间隔的 $N$ 个点使每间隔长度恰 $2\pi/N$，达到下界。均匀随机样本由第三十九章给 $R_N\sim\pi\log N/N$ 几乎处处，所以随机覆盖半径除以最优覆盖半径的比值约为 $\log N$。

</div>

## 第四十一章

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

**解 41.1。** 质量坐标为 $\operatorname{Beta}(2,3)$，密度 $12u(1-u)^2$。生存概率为 $(1-u)^4+4u(1-u)^3=(1-u)^3(1+3u)$；代入 $u=0,1$，其差为一，亦给密度积分一。由矩式得均值 $2/5$、方差 $2\cdot3/(5^2\cdot6)=1/25$。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

**解 41.2。** $d=2$ 时 $\kappa_2=\pi$，均匀单位体积密度一，故 $n\pi D_{n,k}^2\Rightarrow\operatorname{Gamma}(k,1)$。当 $k=3$，(41.9) 对 $p=2$ 给 $3/\pi$，对 $p=4$ 给 $\Gamma(5)/(\Gamma(3)\pi^2)=12/\pi^2$。这些结果只需局部欧氏首项，环面形状不改变常数。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

**解 41.3。** $0\le r\le L/2$ 时球弧长 $2r$，质量 $2r/L$，所以 $D_{n,k}=(L/2)U_{n,k}$。因此精确有
$$
\mathbb E D_{n,k}^p=(L/2)^p\frac{\Gamma(k+p)\Gamma(n+1)}{\Gamma(k)\Gamma(n+1+p)}.
$$
$k=1,p=2$ 时化简为 $L^2/[2(n+1)(n+2)]$。最大可能半径 $L/2$ 的端点具有概率零，不影响公式。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

**解 41.4。** 在角度零处 $q_0(r)\sim r^3/(6\pi)$。取 $r=t n^{-1/3}$，则 $nq_0(r)\to t^3/(6\pi)$。Gamma 形状二的尾概率为 $e^{-u}(1+u)$，故 $n^{1/3}D_{n,2}$ 的极限生存概率是 $e^{-t^3/(6\pi)}(1+t^3/(6\pi))$（$t\ge0$）。用 (41.10) 取 $p=\gamma=3$，极限 $n\mathbb E D_{n,2}^3=6\pi\,\Gamma(3)/\Gamma(2)=12\pi$。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

**解 41.5。** $\mathbb EU_{n,k_n}=k_n/(n+1)\to b$，方差 $k_n(n-k_n+1)/[(n+1)^2(n+2)]\le1/[4(n+2)]\to0$。由 Chebyshev 得依概率收敛到 $b$。固定 $k$ 时质量本身趋零且乘 $n$ 才有非退化极限；此处质量在零与一之间收敛到固定内点，乘 $n$ 会趋向无穷（依概率）。若 $q_x$ 在达到一之前连续严格递增，则对 $b$ 的逆函数连续，在 $b$ 处的连续映射定理给 $D_{n,k_n}\to q_x^{-1}(b)$ 依概率。

</div>

## 第四十二章

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

**解 42.1。** 各自空概率 $(3/4)^2=9/16$。不相交时联合空概率 $(1-1/4-1/4)^2=1/4$，协方差 $1/4-(9/16)^2=-17/256$。完全重合时联合空即同一事件，概率 $9/16$，协方差 $9/16-(9/16)^2=63/256$。虽边缘概率相同，协方差符号相反。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

**解 42.2。** 第一项的底为 $1-a-b+c$，第二项可写为 $(1-a-b+ab)^n$。两底均非负且对正整数 $n$ 取 $n$ 次幂严格保序（包括零），故差的符号恰同 $c-ab$ 的符号，等号也等价。球不相交只是给 $c=0\le ab$ 的一个充分情形，并非这一符号判据的条件；相交时依交叠质量相对于独立基准 $ab$ 的大小判断。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

**解 42.3。** 积分上界为 $2\int_0^\infty u^5e^{-u^2}du$。令 $t=u^2$，$u^5du=\frac12t^2dt$，得到 $\int_0^\infty t^2e^{-t}dt=\Gamma(3)=2$。全象限的相应上界为两倍，即四。幂次 $-1-2p/d=-3$，故 $\operatorname{Var}Z_n=O(n^{-3})$，再乘 $n^2$ 得 $\operatorname{Var}(nZ_n)=O(n^{-1})$。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

**解 42.4。** 对 $2^j\le n<2^{j+1}$ 单调性给 $2^{-p/d}(2^{j+1})^{p/d}Z_{2^{j+1}}\le n^{p/d}Z_n\le2^{p/d}(2^j)^{p/d}Z_{2^j}$。故下上极限界为 $2^{-p/d}L$ 和 $2^{p/d}L$，中间仍有正宽度，因为 $p>0,L>0$。例如人为构造单调序列在 $[2^j,2^{j+1})$ 取常值 $L2^{-jp/d}$，几何子列精确等于目标，但归一全序列在区间内周期上升后跳落。需要可数倍率趋一并让各自概率一事件同时成立，才可消除这项误差。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

**解 42.5。** 等间距误差由 (42.9) 为 $L/(4n)=3/n$，凸性证明最小。均匀随机期望 (42.10) 为 $6/(n+1)$，而 (42.8) 给 $nZ_n\to6$ 几乎必然。因此 $Z_n/(3/n)\to2$ 几乎必然。三个不等间隙的实际误差为 $(2^2+4^2+6^2)/(4\cdot12)=56/48=7/6$，确实大于 $n=3$ 时最优误差一。

</div>

## 第四十三章

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

**解 43.1。** 形状参数为 $(2,3)$；均值 $2/5$。由 (43.5)，方差 $2\cdot4\cdot6/(10^2\cdot12)=1/25$。三阶矩由 (43.4) 为 $2\cdot3\cdot4/(5\cdot6\cdot7)=4/35$。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

**解 43.2。** 此时为 $\operatorname{Beta}(1/2,1)$ 分布，密度 $(1/2)x^{-1/2}$。从零积分到 $x$ 得分布函数 $\sqrt{x}$，在两个端点零与一分别取零与一。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

**解 43.3。** 此时 $V_0=2\cdot2\cdot6/(8^2\cdot10)=3/80$。正交时因子为 $-1/7$，得 $-3/560$；当内积平方为 $1/8$ 时因子为零，故协方差零；同方向时因子一，得 $3/80$。最后一个恰是单个投影比例的方差。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

**解 43.4。** 每个方向的方差均为 $V_0$，不同的正交方向协方差为 $-V_0/(d-1)$。故

$$
\operatorname{Var}(\overline X)=\frac{1}{m^2}
\left(mV_0-\frac{m(m-1)V_0}{d-1}\right)
=\frac{V_0}{m}\frac{d-m}{d-1}.
$$

$m=d$ 时为零，因为此时 $\sum_{j=1}^d X_{u_j}$ 就是投影矩阵在一组正交基上对角元之和，恒为 $k$，其平均恒为 $k/d$。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

**解 43.5。** $\mathbb E P_{11}^2=k(k+2)/(d(d+2))=8/35$；由 (43.7)，$\mathbb E P_{12}^2=k(d-k)/(d(d-1)(d+2))=6/140=3/70$。于是 $8/35+4(3/70)=2/5$，恰为 $\mathbb E P_{11}=k/d$。这也核对了幂等式 $(P^2)_{11}=\sum_j P_{1j}^2=P_{11}$ 的期望。

</div>

## 第四十四章

<div data-mb-solution="ch44-ex01-answer" data-mb-for="ch44-ex01">

**解 44.1。** 上尾不超过 $\exp[-50(1/2-\log(3/2))]$；下尾不超过 $\exp[-50(-1/2-\log(1/2))]$。粗总界从 (44.2) 为 $2\exp[-100(1/2)^2/8]=2e^{-25/8}$。前两式保留了上、下尾不同形状。

</div>

<div data-mb-solution="ch44-ex02-answer" data-mb-for="ch44-ex02">

**解 44.2。** $M=101\cdot100/2=5050$。由 (44.5)，可取 $k=\lceil32\log(101000)\rceil$。这个充分维数大于五十（例如 $101000>e^2$ 即给 $32\log(101000)>64$）；所以若原空间维数为五十，该粗充分界并不保证降维，直接取恒等映射即可精确保距。不能从这个上界推断更低维映射一定不存在。

</div>

<div data-mb-solution="ch44-ex03-answer" data-mb-for="ch44-ex03">

**解 44.3。** 两正值的比值落在 $[0.95/1.05,\ 1.05/0.95]=[19/21,\ 21/19]$，故对一的偏差至多 $\max(2/21,2/19)=2/19\approx0.10526<0.11$，足以保证所要求的误差。分子分母相关并不影响这个确定性区间估计。

</div>

<div data-mb-solution="ch44-ex04-answer" data-mb-for="ch44-ex04">

**解 44.4。** 由极化恒等式，原内积为零，所以

$$
|\langle Ax,Ay\rangle|\le
\frac{\varepsilon}{4}(|x+y|^2+|x-y|^2)
=\frac{\varepsilon}{4}(2+2)=\varepsilon.
$$

相对内积误差通常以 $|\langle x,y\rangle|$ 为分母，此处为零，无法定义有限的非零相对误差尺度；只能作上述绝对误差声明。

</div>

<div data-mb-solution="ch44-ex05-answer" data-mb-for="ch44-ex05">

**解 44.5。** 由秩–零度定理，$\ker A$ 含非零向量 $v$，取两点 $0,v$，投影后都为零而原距离为 $|v|>0$，平方距离比例为零。定理 44.2 只对取样前预先固定的有限点集给高概率保证；上述反例是在已知矩阵后从它的核中挑选点对，违背固定点集的假设，故不矛盾。

</div>

## 第四十五章

<div data-mb-solution="ch45-ex01-answer" data-mb-for="ch45-ex01">

**45.1 解。** $f_\beta(0,a)=\beta^{-1}\log(1+e^{\beta a})$。若 $a\ge0$，减去 $a$ 后是 $\beta^{-1}\log(1+e^{-\beta a})$；若 $a\le0$，最大值为零，差即 $\beta^{-1}\log(1+e^{\beta a})$。统一写为 $\beta^{-1}\log(1+e^{-\beta|a|})\in[0,\log2/\beta]$，核对 (45.1)。

</div>

<div data-mb-solution="ch45-ex02-answer" data-mb-for="ch45-ex02">

**45.2 解。** 令 $\widetilde X_i=X_i+Z$，则 $\widetilde X_i-\widetilde X_j=X_i-X_j$，增量方差完全相同。对每个样本，$\max_i(X_i+Z)=Z+\max_iX_i$。取期望、用 $\mathbb EZ=0$，得最大值期望不变；这一步甚至不需要独立性，独立性只是保证比较对象仍是中心高斯族的一种充分方式。

</div>

<div data-mb-solution="ch45-ex03-answer" data-mb-for="ch45-ex03">

**45.3 解。** $\sup_{x\in T}g\cdot x=|\langle g,v\rangle|$，为方差 $\|v\|^2$ 的中心高斯的绝对值，故 $w(T)=\|v\|\sqrt{2/\pi}$。若 $v\ne0$，点数二、分离距离 $2\|v\|$，(45.9) 给下界 $\sqrt2c_0\|v\|\sqrt{\log2}$，与精确值同为 $\|v\|$ 乘绝对常数，但常数不锐。$v=0$ 时宽度为零。

</div>

<div data-mb-solution="ch45-ex04-answer" data-mb-for="ch45-ex04">

**45.4 解。** $X_1-X_2=2g$，方差四；$Y_1-Y_2=h_1-h_2$ 的方差为二。因此定理 45.2 给 $\mathbb E\max X_i\ge\mathbb E\max Y_i$。直接算 $\max X_i=|g|$，期望 $\sqrt{2/\pi}$。用 $\max(h_1,h_2)=(h_1+h_2+|h_1-h_2|)/2$，期望为 $\frac12\sqrt2\sqrt{2/\pi}=1/\sqrt\pi$，故确实严格较小。

</div>

<div data-mb-solution="ch45-ex05-answer" data-mb-for="ch45-ex05">

**45.5 解。** 标准坐标单位向量的两两距离是 $\sqrt2$，所以 $d\ge2$ 时 (45.9) 给 $w(T)\ge c_0\sqrt{\log d}$。若只知道 $T$ 包含一支坐标向量，最大值比较中的独立样本规模为一，$\mathbb E g_1=0$；不能推出任何严格正的分离型下界（单点集合宽度确为零）。

</div>

## 第四十六章

<div data-mb-solution="ch46-ex01-answer" data-mb-for="ch46-ex01">

**46.1 解。** 取 $\sigma=2$，(46.1) 得 $\mathbb E\max_jZ_j\le2\sqrt{2\log M}$。其证明仅对各单变量使用高斯指数矩并求和，再利用对数的凹性；不对各变量的指数乘积求期望，所以完全不需要独立性。

</div>

<div data-mb-solution="ch46-ex02-answer" data-mb-for="ch46-ex02">

**46.2 解。** 对一维标准高斯 $g$，$\sup_{x\in[0,1]}gx=\max(g,0)$，故宽度为 $1/\sqrt{2\pi}$。用等距网点覆盖区间可使点数不超过 $1+\lceil1/r\rceil$；在 $0<r\le1$ 时它不超过 $3/r$，故熵积分不超过 $\int_0^1\sqrt{\log(3/r)}\,dr$。令 $r=e^{-u}$，积分变为 $\int_0^\infty\sqrt{\log3+u}\,e^{-u}\,du<\infty$。

</div>

<div data-mb-solution="ch46-ex03-answer" data-mb-for="ch46-ex03">

**46.3 解。** 因可以直接用全体 $T$ 覆盖，任意 $r>0$ 有 $N(T,r)\le m$，故 (46.4) 给 $w(T)\le12D\sqrt{\log m}$。另取固定 $x_0\in T$，所有中心变量 $\langle g,x-x_0\rangle$ 方差不超过 $D^2$，而 $\mathbb E\sup_{x\in T}\langle g,x-x_0\rangle=w(T)$。引理 46.1 直接得更优界 $D\sqrt{2\log m}$。若 $m=1$，两界都为零，与宽度相符。

</div>

<div data-mb-solution="ch46-ex04-answer" data-mb-for="ch46-ex04">

**46.4 解。** 对每个 $g$，线段上内积的最大值由某个端点取得，故两集合的支撑函数相同，期望也相同。若 $v\ne0$，两点集合在 $r<\|v\|$ 时只需要两个球覆盖；线段长 $2\|v\|$，每个半径 $r$ 的球沿该直线覆盖长度至多 $2r$，从而覆盖数至少 $\|v\|/r$，在 $r\downarrow0$ 时发散。熵及几何覆盖信息并不完全由宽度决定。

</div>

<div data-mb-solution="ch46-ex05-answer" data-mb-for="ch46-ex05">

**46.5 解。** 对任意固定 $g$，
$\sup_{x\in T,y\in S}\langle g,x+y\rangle=\sup_{x\in T}\langle g,x\rangle+\sup_{y\in S}\langle g,y\rangle$，因为可以独立选择两项的最大点。取期望即证。给定长方体是各坐标线段 $[-a_i e_i,a_i e_i]$ 的 Minkowski 和；每条线段宽度为 $a_i\mathbb E|g_i|=a_i\sqrt{2/\pi}$，所以总宽度 $\sqrt{2/\pi}\sum_i a_i$。

</div>

<div data-mb-solution="ch47-ex01-answer" data-mb-for="ch47-ex01">

高斯噪声有均值零、方差一。直接平均得 $P_t x_j=e^{-t}x_j$；平方时的交叉项均值零，故 $P_t(x_j^2-1)=e^{-2t}x_j^2+(1-e^{-2t})-1=e^{-2t}(x_j^2-1)$。二次中心量的指数衰减系数是一次量的两倍。

</div>

<div data-mb-solution="ch47-ex02-answer" data-mb-for="ch47-ex02">

记 $K^2=\|b\|^2$，则 $\int e^{b\cdot x}d\gamma_d=e^{K^2/2}$；由一维正态变换求导或配方，$\int (b\cdot x)e^{b\cdot x}d\gamma_d=K^2e^{K^2/2}$。熵为 $K^2e^{K^2/2}-(K^2/2)e^{K^2/2}=(K^2/2)e^{K^2/2}$。另一方面 $\nabla h=bh$，所以 $\tfrac12\int\|\nabla h\|^2/h\,d\gamma_d$ 也是这个值。若要在定理的有界函数类中证明常数不能更小，可用 $h_C(x)=\exp(C\tanh((b\cdot x)/C))$ 逼近：指数绝对值至多 $|b\cdot x|$，其梯度范数至多 $\|b\|$，且两者逐点趋向线性指数及其梯度。高斯指数可积性允许熵和右边同时取极限。

</div>

<div data-mb-solution="ch47-ex03-answer" data-mb-for="ch47-ex03">

小 $\epsilon$ 保证 $h>0$，用 $(1+z)\log(1+z)=z+z^2/2+O(|z|^3)$，有界 $f$ 允许积分余项。将 $z=\epsilon f$ 与 $z=\epsilon\mathbb E f$ 的两式相减，左边为 $\epsilon^2\operatorname{Var}(f(G))/2+O(|\epsilon|^3)$。右边为 $\epsilon^2\mathbb E[\|\nabla f(G)\|^2/(1+\epsilon f(G))]/2$。除以 $\epsilon^2/2$ 再取极限，得到所需方差界。

</div>

<div data-mb-solution="ch47-ex04-answer" data-mb-for="ch47-ex04">

由反三角不等式，$|\|Ax+b\|-\|Ay+b\||\le\|A(x-y)\|\le\|A\|_{\rm op}\|x-y\|$。均值由 Cauchy–Schwarz 至多 $\sqrt{\mathbb E\|AG+b\|^2}=\sqrt{\|A\|_{\rm F}^2+\|b\|^2}$，因为交叉项期望为零。若 $A\ne0$，超过这条均值上界再加 $u>0$ 的概率至多 $\exp[-u^2/(2\|A\|_{\rm op}^2)]$；$A=0$ 时输出常数。

</div>

<div data-mb-solution="ch47-ex05-answer" data-mb-for="ch47-ex05">

$|\max_i x_i-\max_i y_i|\le\max_i|x_i-y_i|\le\|x-y\|$。令 $u=\sqrt{2\log(2/\delta)}$，定理 47.2 直接对整个最大值函数给 $\mathbb P(|f(G)-\mathbb Ef(G)|\ge u)\le\delta$。其中心是最大值自己的平均，已容纳方向变多带来的平均高度，不需要先将事件拆成各坐标上尾。

</div>

<div data-mb-solution="ch48-ex01-answer" data-mb-for="ch48-ex01">

两数的最大值等于和的一半加绝对差的一半，故 $\mathbb E F_T(G)=\tfrac12\mathbb E|G\cdot(u-v)|=\|u-v\|/\sqrt{2\pi}$。跨度就是该绝对差，均值为 $\sqrt{2/\pi}\|u-v\|=2w(T)$。若 $u=v$，两结果同为零。

</div>

<div data-mb-solution="ch48-ex02-answer" data-mb-for="ch48-ex02">

在（48.2）令右边不超过 $\delta$，取 $m\ge(2R^2/\epsilon^2)\log(2/\delta)$ 的整数即可。半跨度平均将 $R$ 换成 $D/2$，故要求 $m\ge[D^2/(2\epsilon^2)]\log(2/\delta)$。两者都还要求实际使用的样本数至少为一；零 Lipschitz 常数时相应读数是常数。

</div>

<div data-mb-solution="ch48-ex03-answer" data-mb-for="ch48-ex03">

逐点 $F_{T+b}(G_i)=F_T(G_i)+G_i\cdot b$，所以同一组样本的配对差是 $m^{-1}\sum_i G_i\cdot b$，方差 $\|b\|^2/m$。半跨度只用 $t-s$，平移完全消掉，两个估计逐样本就相同，差为零。

</div>

<div data-mb-solution="ch48-ex04-answer" data-mb-for="ch48-ex04">

$\sqrt nA$ 的各项是标准正态；所问事件等于 $\|\sqrt nA\|_{\rm op}$ 超过 $\sqrt n+\sqrt m+\sqrt n\,\epsilon$。将 $t=\sqrt n\,\epsilon$ 代入（48.3），上界为 $e^{-n\epsilon^2/2}$。

</div>

<div data-mb-solution="ch48-ex05-answer" data-mb-for="ch48-ex05">

固定实现的 $T=\{q\}$，对另一份独立 $G'$ 平均，$\mathbb E(G'\cdot q)=0$，宽度为零。可用来选方向的原 $G$ 给 $F_{T(G)}(G)=\|G\|$。其平方是 $\chi_d^2$，故 $\|G\|^2/d$ 的均值一、方差 $2/d$，依概率趋一；于是 $\|G\|\ge\sqrt d/2$ 的概率趋一，与误用固定单位方向所得指数小尾完全不同。条件在 $T(G)$ 后，原 $G$ 改变了分布，不能套用（48.1）。

</div>


## 第四十九章

<div data-mb-solution="ch49-ex01-answer" data-mb-for="ch49-ex01">

$r=0.2$ 时有两个长空档 $0.4,0.35$，故有两个分量。不同块的点之间无论往圆的哪个方向走，都至少跨一个严格大于 $0.2$ 的空档，因此没有任何边能跨块。$r=0.36$ 时只剩 $0.4$ 一个长空档，其余相邻边连接所有点，图连通。

</div>

<div data-mb-solution="ch49-ex02-answer" data-mb-for="ch49-ex02">

把第一点转到 0，第二点坐标 $U$ 均匀。最短距离不超过 $r$ 当且仅当 $U\le r$ 或 $U\ge1-r$，概率 $2r$。两段间距不能都不大于 $r$，故 $\mathbb P(Z_r=0)=0$。生成函数给 $\mathbb P(Z_r=1)=2(1-r)-2(1-2r)=2r$，同样得到连通概率。

</div>

<div data-mb-solution="ch49-ex03-answer" data-mb-for="ch49-ex03">

指定一个长空档的概率为 $(2/3)^2$，指定两个同时长的概率为 $(1/3)^2$，指定三个为零。生成函数在 $0$ 取值给 $1-3(4/9)+3(1/9)=0$，一阶导数给 $3(4/9)-6(1/9)=2/3$；剩下 $Z_r=2$ 的概率为 $1/3$，$Z_r=3$ 不可能。圆周能够绕开一个空档，因此连通概率为 $2/3$，不是零。

</div>

<div data-mb-solution="ch49-ex04-answer" data-mb-for="ch49-ex04">

$\mathbb E Z_r=n(1-r)_+^{n-1}$。两个不同指示的协方差为 $(1-2r)_+^{n-1}-(1-r)_+^{2(n-1)}$。当 $0\le r\le1/2$，$1-2r\le(1-r)^2$；当 $r>1/2$，两处同长已无可能，所以协方差仍不为正。直观上，给一段较多长度，会挤占别段可用的总长度。

</div>

<div data-mb-solution="ch49-ex05-answer" data-mb-for="ch49-ex05">

最短圆周距离最多是 $1/2$，故 $r\ge1/2$ 时每对点都有边。另一方面，若两个间距都严格大于 $r$，其和严格超过 1，与总长度为 1 矛盾。因此长空档至多一个，按分量判据也必连通。

</div>

## 第五十章

<div data-mb-solution="ch50-ex01-answer" data-mb-for="ch50-ex01">

该差的均值为零、方差为 $(\log n+x)^2/n\to0$，所以由 Chebyshev 不等式依概率趋零。在差小于 $\epsilon$ 的事件上，实际阈值不低于 $\log n+x-\epsilon$、不高于 $\log n+x+\epsilon$。阈值升高只减少超越数，故确定阈值的两个计数从两侧夹住实际计数；补事件概率趋零。

</div>

<div data-mb-solution="ch50-ex02-answer" data-mb-for="ch50-ex02">

圆周极限为 $e^{-\lambda}(1+\lambda)$，区间极限为 $e^{-\lambda}$，两者差 $\lambda e^{-\lambda}$，即恰好出现一个长空档的 Poisson 极限概率。$x=0$ 对应 $\lambda=1$，这个差为 $1/e$。

</div>

<div data-mb-solution="ch50-ex03-answer" data-mb-for="ch50-ex03">

任取实常数 $M$，若 $x_n\to+\infty$，充分大 $n$ 时实际半径至少为 $(\log n+M)/n$。其连通概率的下极限因此不小于固定 $x=M$ 的极限；令 $M\to+\infty$，$\lambda\to0$，上下极限都为 1。若 $x_n\to-\infty$，类似地用固定 $M$ 给上界，再令 $M\to-\infty$ 使 $\lambda\to\infty$，两种连通概率都趋于零。

</div>

<div data-mb-solution="ch50-ex04-answer" data-mb-for="ch50-ex04">

有限样本有 $\mathbb E Z_{r_n}=n(1-r_n)^{n-1}$。取对数为 $\log n-(n-1)r_n+O(nr_n^2)=-x+o(1)$，所以均值趋于 $e^{-x}$。但均值不能决定 $Z_{r_n}\le1$ 的概率，例如一个恒等于 1 的变量与等概率取 0、2 的变量均值相同，落在 $\{0,1\}$ 的概率却分别为 1 与 $1/2$。还需计数的分布极限。

</div>

<div data-mb-solution="ch50-ex05-answer" data-mb-for="ch50-ex05">

圆上分量数是 $\max(1,Z)$，两个分量对应 $Z=2$，故极限为 $e^{-\lambda}\lambda^2/2$。直线每个内部长空档都切断一次，分量数是 $1+Z_{\rm int}$，两个分量对应内部长空档恰有一个，极限是 $e^{-\lambda}\lambda$。

</div>


## 第五十一章

<div data-mb-solution="ch51-ex01-answer" data-mb-for="ch51-ex01">

$U$ 均匀于 $[0,3/2]$，可接纳第二辆当且仅当 $U\ge1$ 或 $3/2-U\ge1$。两个范围各长 $1/2$，互不重叠，概率为 $1/(3/2)=2/3$。最多停两辆，故 $f(5/2)=1+2/3=5/3$；代入递推也得 $1+[2/(3/2)](1/2)=5/3$。

</div>

<div data-mb-solution="ch51-ex02-answer" data-mb-for="ch51-ex02">

该区间内 $f(x)=1+2(x-2)/(x-1)$，所以导数为 $2/(x-1)^2>0$。比较来自按第一辆车的位置平均后的函数，不声称两个不同街长下用同一反馈序列时，最终车数逐路径排序。

</div>

<div data-mb-solution="ch51-ex03-answer" data-mb-for="ch51-ex03">

被积非负，交换后得到 $\int_0^\infty f(u)\int_{u+1}^\infty e^{-sx}\,dx\,du=(e^{-s}/s)M(s)$。因 (51.1) 乘以 $x-1$ 的左端变换为 $-M'-M$，右端变换给 $e^{-s}/s^2+2e^{-s}M/s$，整理为 $M'+(1+2e^{-s}/s)M=-e^{-s}/s^2$。

</div>

<div data-mb-solution="ch51-ex04-answer" data-mb-for="ch51-ex04">

$H(u)/H(M)=(M/u)^2\exp(2\int_M^u e^{-v}\,dv/v)$。指数里的积分介于 0 与 $e^{-M}/M$，因为 $1/v\le1/M$。再用 $\int_M^\infty(M/u)^2du=M$，得到上下界。

</div>

<div data-mb-solution="ch51-ex05-answer" data-mb-for="ch51-ex05">

终局空余长度为街长减已放置单位长度之和，期望空余占比趋于 $1-c_*\approx0.252402$。一般地令 $Z_n$ 对每个 $n$ 都是公平 Bernoulli，均值恒为 $1/2$，但 $|Z_n-1/2|=1/2$ 几乎必然，不能依概率收敛到 $1/2$。同样的逻辑差别要求停车模型另证集中，而非从期望计算直接跳过去。

</div>

## 第五十二章

<div data-mb-solution="ch52-ex01-answer" data-mb-for="ch52-ex01">

全部 $E_k(0)=1$。故 (52.1) 给 $E'_1(0)=-2$、$E'_2(0)=-3$。式 (52.2) 的对数导数为 $-(k-1)-2e^{-t}$，在 0 时乘 $E_k(0)=1$ 给同样结果。

</div>

<div data-mb-solution="ch52-ex02-answer" data-mb-for="ch52-ex02">

只要某条内部边在 $t$ 以前响过，当时两端空则已接受，若未接受也已有一端被别的二聚体永久占用，两种情形都与最后整段全空矛盾。因此内部 $k-1$ 个时钟都晚于 $t$，概率为 $e^{-(k-1)t}$，这只是必要条件；外部边仍可能占据空段端点。

</div>

<div data-mb-solution="ch52-ex03-answer" data-mb-for="ch52-ex03">

三条边中每条最先响的概率均为 $1/3$。中间边最先接受时，两端边都被挡住，只接受一个；任一端边先接受时，另一端边与它不冲突且迟早接受，共两个。因此期望为 $(1/3)1+(2/3)2=5/3$，平均占用比例为 $2(5/3)/4=5/6$。

</div>

<div data-mb-solution="ch52-ex04-answer" data-mb-for="ch52-ex04">

(52.2) 给 $E_2(t)\to0$，故两格同时空闲的概率为零。每格空闲概率 $e^{-2}$，于是恰有一格空闲的概率为 $2e^{-2}$，两格都占的概率 $1-2e^{-2}$。空闲指示协方差为 $0-(e^{-2})^2=-e^{-4}<0$。

</div>

<div data-mb-solution="ch52-ex05-answer" data-mb-for="ch52-ex05">

写 $\gamma(r)=\operatorname{Cov}(I_0,I_r)$，平移不变性给
$\operatorname{Var}(N^{-1}\sum_{i=1}^N I_i)=N^{-2}[N\gamma(0)+2\sum_{r=1}^{N-1}(N-r)\gamma(r)]$。取绝对值得上界 $[\gamma(0)+2\sum_{r\ge1}|\gamma(r)|]/N$。协方差趋零本身不限制这个级数的大小，不能从相同推导得到 $1/N$ 速率；例如缓慢衰减的幂次相关会在这个和中累积。

</div>

## 第五十三章

<div data-mb-solution="ch53-ex01-answer" data-mb-for="ch53-ex01">

两个点的每一坐标谁大，各自是独立公平比较。因此某一个指定点支配另一个的概率 $2^{-d}$，两种方向互斥，得 $P(M_2=1)=2^{1-d}$、$P(M_2=2)=1-2^{1-d}$。所以 $EM_2=2-2^{1-d}$。式（53.1）第一项积分展开 $1-v$，用 $\int_0^1 v^{a-1}(-\log v)^{d-1}dv=(d-1)!/a^d$，也给 $2(1-2^{-d})$。

</div>

<div data-mb-solution="ch53-ex02-answer" data-mb-for="ch53-ex02">

三维时 $EM_n=ET_n^2/2$，指数间隔分别有均值 $1/k$、方差 $1/k^2$ 且互相独立，故 $ET_n^2=H_n^2+H_n^{(2)}$。对 $n=3$，$H_3=11/6$、$H_3^{(2)}=49/36$；均值为 $(121/36+49/36)/2=85/36$。

</div>

<div data-mb-solution="ch53-ex03-answer" data-mb-for="ch53-ex03">

独立纪录指示量给 $E[s^{M_n}]=\prod_{k=1}^n(1+(s-1)/k)$。只有第一项记录时，概率 $\prod_{k=2}^n(1-1/k)=1/n$。每项皆为记录时，概率 $\prod_{k=1}^n1/k=1/n!$。对 $n=1$ 两种事件相同，公式均为一。

</div>

<div data-mb-solution="ch53-ex04-answer" data-mb-for="ch53-ex04">

对于连续分布，概率积分变换使 $F(X)$ 均匀，两个独立均匀值相等的概率为零。原函数非减，故严格顺序唯一可能丢失于变换后出现并列；这在有限样本的所有对和坐标上取并集仍是零概率事件。坐标独立使变换后的点在立方体均匀，所以可以用均匀模型的全部偏序计数结果。

</div>

<div data-mb-solution="ch53-ex05-answer" data-mb-for="ch53-ex05">

每对可比较概率 $2^{1-d}$，因此存在可比较对的概率不超过 $\binom n2 2^{1-d}=n(n-1)2^{-d}$。若 $d\ge(2+\delta)\log_2 n$，该界至多 $n^{-\delta}$，所以 $P(M_n=n)\to1$。这是维数随样本增大的另一个区间，不和固定维数的对数公式矛盾。

</div>

## 第五十四章

<div data-mb-solution="ch54-ex01-answer" data-mb-for="ch54-ex01">

一维 $EM_{n+1}=1$，故 $EV_n=1/(n+1)$；二维 $EM_{n+1}=H_{n+1}$，所以 $EV_n=H_{n+1}/(n+1)$。二维前沿点数逐渐增至对数规模，而未覆盖体积的平均却以 $(\log n)/n$ 趋零。

</div>

<div data-mb-solution="ch54-ex02-answer" data-mb-for="ch54-ex02">

第一组 $v=w=1/2,c=1/4$。两个空置事件交概率 $(1/4)^n$ 正好等于各自概率 $(1/2)^n$ 的乘积，因此独立。第二组 $v=w=c=1/4$，两指示量实际是同一伯努利变量；协方差为 $(3/4)^n[1-(3/4)^n]$，对 $n\ge1$ 严格为正。

</div>

<div data-mb-solution="ch54-ex03-answer" data-mb-for="ch54-ex03">

$V_1=1-X_{11}X_{12}$，两个分量独立均匀。期望 $1-(1/2)^2=3/4$，方差等于乘积的方差 $(1/3)^2-(1/2)^4=7/144$。两个二维点可比较概率 $1/2$，故 $EM_2=3/2$，一半正是 $3/4$。

</div>

<div data-mb-solution="ch54-ex04-answer" data-mb-for="ch54-ex04">

给定原样本后，未支配的探测数量服从参数 $r,V_n$ 的二项分布；比例的条件均值 $V_n$，条件方差 $V_n(1-V_n)/r$。全方差给
$\operatorname{Var}(\widehat V_{n,r})=\operatorname{Var}(V_n)+E[V_n(1-V_n)]/r$。
用 $EV_n$ 的平方归一化，第一项趋零，第二项至多 $1/(rEV_n)$。所以只要 $rEV_n\to\infty$，例如 $r(\log n)^{d-1}/n\to\infty$，就有结论。

</div>

<div data-mb-solution="ch54-ex05-answer" data-mb-for="ch54-ex05">

$P(V_n>u)=(1-u)^n$（$0\le u\le1$）。积分给均值 $1/(n+1)$、二阶矩 $2/[(n+1)(n+2)]$，故方差 $n/[(n+1)^2(n+2)]$。对固定 $y\ge0$，$P(nV_n>y)=(1-y/n)^n\to e^{-y}$，得到单位指数极限。相对方差等于 $n/(n+2)\to1$，并没有趋零。

</div>

## 第五十五章

<div data-mb-solution="ch55-ex01-answer" data-mb-for="ch55-ex01">

支撑函数取各顶点投影的最大值，即 $h(\theta)=\max(0,3\cos\theta,4\sin\theta)$。横向宽度 $3$，竖向宽度 $4$。每条边的绝对投影在半圈上的积分是其长度的两倍，三条边长度是 $3,4,5$；投影总变差又等于宽度的两倍，故宽度积分是 $3+4+5=12$。

</div>

<div data-mb-solution="ch55-ex02-answer" data-mb-for="ch55-ex02">

三种排列的部分和（从零起）是 $(0,3,1,2)$、$(0,-2,-1,2)$、$(0,1,4,2)$。各自最后纪录增量为 $0,2,0$，总和为 $2=(3-2+1)^+$。原来固定顺序的最后一步不抬高纪录，不能把它等同净涨幅；循环平均把起点的偏向消掉了。

</div>

<div data-mb-solution="ch55-ex03-answer" data-mb-for="ch55-ex03">

同向、反向、正交的概率依次为 $1/4,1/4,1/2$，末点半径分别为 $2,0,\sqrt2$，故 $\mathbb E\|S_2\|=(1+\sqrt2)/2$。步一半径恒一，公式给 $(5+\sqrt2)/2$。直接的凸包周长三种分别为 $4,2,2+\sqrt2$，第一、二种线段使用双倍长度；加权仍为 $(5+\sqrt2)/2$。

</div>

<div data-mb-solution="ch55-ex04-answer" data-mb-for="ch55-ex04">

由 $x^{-1/2}$ 递减，
$$
2\sqrt{n+1}-2\le\sum_{k=1}^n k^{-1/2}\le 1+\int_1^n x^{-1/2}\,dx=2\sqrt n-1.
$$
因此 $2\sqrt n-\sum k^{-1/2}$ 至少一、至多二；乘上 $\sqrt{2\pi T/n}$ 即得要求的误差尺度。公式的网格输入若非等间距，增量不再同律，这个精确求和不能照搬。

</div>

<div data-mb-solution="ch55-ex05-answer" data-mb-for="ch55-ex05">

可交换两步总是先走出一段再折回，凸周长 $2\|v\|$，右边因 $S_2=0$ 也为 $2\|v\|$。固定 $(v,-2v)$ 时凸包是 $-v$ 至 $v$ 的线段，周长 $4\|v\|$；若误套公式会得 $2(\|v\|+\|v\|/2)=3\|v\|$。循环恒等式本身照样成立，但没有可交换性不能把单一顺序的纪录均值与所有循环平均等同。

</div>

## 第五十六章

<div data-mb-solution="ch56-ex01-answer" data-mb-for="ch56-ex01">

$h'=\langle c,u_\theta^\perp\rangle$。展开 $h^2$ 时，线性交叉项因 $\int_0^{2\pi}u_\theta d\theta=0$ 消去；$\langle c,u_\theta\rangle^2$ 和 $\langle c,u_\theta^\perp\rangle^2$ 的角积分相同，因为相差平移四分之一圈。只剩常数 $R^2$ 的半积分 $\pi R^2$。

</div>

<div data-mb-solution="ch56-ex02-answer" data-mb-for="ch56-ex02">

第一象限 $h=a(\cos\theta+\sin\theta)$，$h'=a(\cos\theta-\sin\theta)$，故差为 $4a^2\sin\theta\cos\theta$。对称性给其他象限的对应绝对值。第一象限积分是 $2a^2$，乘四再乘 $1/2$，得 $4a^2$。轴向只有有限个角度，不改变积分，并不需要在那里定义导数。

</div>

<div data-mb-solution="ch56-ex03-answer" data-mb-for="ch56-ex03">

用尾积分 $\mathbb E M_G=\int_0^\infty e^{-2a^2/T}\,da=\sqrt{\pi T}/(2\sqrt2)$，以及 $\mathbb E M_G^2=\int_0^\infty e^{-2z/T}\,dz=T/2$。第一式乘 $2\pi$ 是平均周长，第二个只给面积公式里的 $\pi\mathbb E h^2$ 项，还须扣除横向平方的 $\pi T/6$。

</div>

<div data-mb-solution="ch56-ex04-answer" data-mb-for="ch56-ex04">

桥在固定 $t$ 的方差是 $t-t^2/T$。代入平均时刻得 $T/4$，但正确值是 $\mathbb E\tau_G-\mathbb E\tau_G^2/T=T/2-T/3=T/6$。代入均值会多扣 $\pi(T/4-T/6)=\pi T/12$，便把平均面积错算小为 $\pi T/4$。

</div>

<div data-mb-solution="ch56-ex05-answer" data-mb-for="ch56-ex05">

线性变换与凸包可交换，面积乘行列式 $ab$，所以 $\mathbb E A=\pi Tab/2$。沿角度 $\theta$ 的投影仍是一维布朗运动，其标准差缩放为 $\sqrt{a^2\cos^2\theta+b^2\sin^2\theta}$，故
$$
\mathbb E L=\sqrt{2T/\pi}\int_0^{2\pi}\sqrt{a^2\cos^2\theta+b^2\sin^2\theta}\,d\theta.
$$
$a=b$ 时积分是 $2\pi a$，面积与周长分别按 $a^2$ 与 $a$ 缩放，与等比例缩放一致。

</div>

## 第五十七章

<div data-mb-solution="ch57-ex01-answer" data-mb-for="ch57-ex01">

$n=3$，周长积分前系数是 $12$，而 $\int_0^1(1-d)\sin(\pi d)\,dd=1/\pi$（分部积分），故 $\mathbb E L_3=12/\pi$。面积积分前系数为 $3$，$\int_0^1(1-d)\sin(2\pi d)\,dd=1/(2\pi)$，因此 $\mathbb E A_3=3/(2\pi)$，后一积分保留全部有向面积的符号。

</div>

<div data-mb-solution="ch57-ex02-answer" data-mb-for="ch57-ex02">

等间距时 $S_{3,n}=n^{-2}$、$S_{5,n}=n^{-4}$，代入确定性 Taylor 界得到 $n^2P_n\to\pi^3/3$、$n^2B_n\to 2\pi^3/3$。随机均值的同尺度常数分别是 $2\pi^3,4\pi^3$，恰好各为对应正多边形常数的六倍。

</div>

<div data-mb-solution="ch57-ex03-answer" data-mb-for="ch57-ex03">

$\mathbb E S_{5,n}=120/[(n+1)(n+2)(n+3)(n+4)]$。所以
$$
\left|\mathbb E P_n-\frac{2\pi^3}{(n+1)(n+2)}\right|
\le\frac{2\pi^5}{(n+1)(n+2)(n+3)(n+4)}.
$$

</div>

<div data-mb-solution="ch57-ex04-answer" data-mb-for="ch57-ex04">

由指数矩 $\mathbb E E^k=k!$，$\operatorname{Var}(E^3)=720-6^2=684$，$\operatorname{Cov}(E^3,E)=24-6=18$，$\operatorname{Var}(E)=1$。故 $\operatorname{Var}(E^3-18E)=684+324-648=360$。归一化分母 $\bar E^3$ 与分子同样随机，它的一阶 Delta 项为 $-18(\bar E-1)$；若把它错误地固定为一，就只会用分子的方差 $684$，忽略分母引入的共同约束和协方差。

</div>

<div data-mb-solution="ch57-ex05-answer" data-mb-for="ch57-ex05">

$n^2B_n\to4\pi^3$，$n^2P_n\to2\pi^3>0$，由连续映射得比值依概率趋二。由联合极限对 $(x,y)\mapsto y-2x$ 应用连续映射，中心常数也相消，可得 $n^{5/2}(B_n-2P_n)\Rightarrow0$，等价于依概率趋零。某尺度上趋零不确定其他尺度的极限；要恢复更高阶的非退化极限，需要进一步计算三次项相消后的五次项。

</div>

## 第五十八章

<div data-mb-solution="ch58-ex01-answer" data-mb-for="ch58-ex01">

正多边形的 $S_{5,n}=n/n^5=n^{-4}$，$S_{7,n}=n^{-6}$，故 $n^4H_n\to\pi^5/10$。随机多边形的常数为 $12\pi^5$，与此前相比为 $120$ 倍，正好来自单位指数的五阶矩 $5!=120$。

</div>

<div data-mb-solution="ch58-ex02-answer" data-mb-for="ch58-ex02">

$n=3,k=2$ 时，一阶矩为 $2!/(n+1)=1/2$，二阶矩为
$$
\frac{3\cdot4!+3\cdot2\cdot(2!)^2}{3\cdot4\cdot5\cdot6}=\frac{96}{360}=\frac4{15}.
$$
方差为 $4/15-1/4=1/60$。

</div>

<div data-mb-solution="ch58-ex03-answer" data-mb-for="ch58-ex03">

$\operatorname{Cov}(E^2,E^3)=120-2\cdot6=108$，$\operatorname{Cov}(E^2,E)=6-2=4$，$\operatorname{Cov}(E^3,E)=24-6=18$，故修正后的协方差为 $108-18\cdot4-4\cdot18+4\cdot18=36$。一般公式 $\Sigma_{23}=5!-(1+6)2!3!=120-84=36$，一致。

</div>

<div data-mb-solution="ch58-ex04-answer" data-mb-for="ch58-ex04">

设第一极限坐标为 $U$，第二为 $V$。相关为 $960\pi^8/\sqrt{40\pi^6\cdot32544\pi^{10}}=960/\sqrt{1301760}$，严格介于零和一。取 $V-24\pi^2U$ 后，协方差变为 $960\pi^8-(24\pi^2)40\pi^6=0$，残差方差为 $(32544-960^2/40)\pi^{10}=9504\pi^{10}>0$。联合正态经线性变换仍联合正态，所以这两个极限坐标独立。

</div>

<div data-mb-solution="ch58-ex05-answer" data-mb-for="ch58-ex05">

$2P_n-B_n=H_n$ 且 $n^4H_n\to12\pi^5$，故 $n^{5/2}(B_n-2P_n)=-n^{-3/2}n^4H_n\to0$。另一方面 $n^{9/2}H_n=\sqrt n\,n^4H_n\to+\infty$（依概率），因为后一个因子趋正数。要得到定理中的高斯极限必须减去发散的中心 $12\pi^5\sqrt n$，等价地先减去原量中心 $12\pi^5/n^4$ 再乘 $n^{9/2}$。

</div>

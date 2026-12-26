# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**解答 1.1。** $i$ 单射，而 $p(x,y,z)=0$ 意味着 $x=y$ 且 $z=0$，所以 $\ker p=\operatorname{im}i$。取 $s(a,b)=(0,a,b)$，则 $ps(a,b)=(a,b)$，故 $p$ 满射且是分裂投影。双积同构为
$$
 k\oplus k^2\longrightarrow k^3,\qquad
 (t,(a,b))\longmapsto i(t)+s(a,b)=(t,t+a,b).
$$
逆把 $(x,y,z)$ 送到 $(x,(y-x,z))$，同时把 $i,p$ 化为标准包含与投影。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**解答 1.2。** 若有 $R$ 线性收缩 $r:R\to k$，因 $i(1)=\varepsilon$，应有 $r(\varepsilon)=1$。但 $R$ 线性给 $r(\varepsilon)=\varepsilon r(1)=0$，因为 $\varepsilon$ 在 $k$ 上作用为零，矛盾。忘掉 $R$ 作用后，只要求 $k$ 线性，映射 $a\mapsto a\cdot1$ 就是右侧投影的截面。此时 $R=k\cdot1\oplus k\cdot\varepsilon$，所以作为向量空间列它分裂。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**解答 1.3。** 取 $U\oplus C$ 到 $U\oplus B$ 的箭头 $1_U\oplus f$，到 $C$ 的箭头为标准投影。若给 $a:T\to U\oplus B$ 与 $b:T\to C$ 且 $\operatorname{pr}_B a=fb$，则从 $T$ 到 $U\oplus C$ 的两个分量必须为 $\operatorname{pr}_U a,b$。这两个分量给出的唯一箭头与投影交换，验证泛性质。到 $C$ 的标准投影以 $U\to U\oplus C$ 的标准包含为核。它是容许满态射，在分裂结构与任意包含分裂列的正合结构中都如此。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**解答 1.4。** 每个 $(V,W)$ 都同构于 $\dim_k V$ 个 $(k,0)$ 和 $\dim_l W$ 个 $(0,l)$ 的双积，所以这两个对象类生成关系群。逐坐标维数在正合列中相加，给同态
$$
 [(V,W)]\longmapsto(\dim_k V,\dim_l W)\in\mathbb Z^2.
$$
该映射分别将两个生成元送到 $(1,0),(0,1)$。这两个度量检验出没有额外关系，故关系群同构于 $\mathbb Z^2$，所列对象类为标准生成元。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**解答 1.5。** 写 $T=\varepsilon|_M$，则 $T^2=0$。取 $\operatorname{im}T$ 的基 $v_1,\ldots,v_r$，选 $u_i$ 使 $Tu_i=v_i$。把 $v_i$ 扩成 $\ker T$ 的基，添入 $w_1,\ldots,w_s$。任意 $m\in M$ 的 $Tm$ 可以用 $v_i$ 展开，从 $m$ 减去相应的 $u_i$ 组合后落在 $\ker T$，故这些向量共同张成 $M$。对任意线性关系先施 $T$，$v_i$ 的独立性给出所有 $u_i$ 的系数为零，再用 $\ker T$ 的基得到其它系数也为零。

每对 $(u_i,v_i)$ 给一个 $R$ 模副本，$u_i$ 对应 $1$，$v_i$ 对应 $\varepsilon$。每个 $w_j$ 给一个 $k$ 模副本。因此 $M\cong R^r\oplus k^s$，其中 $r=\dim_k\varepsilon M$、$s=\dim_k M-2r$。在分裂结构中，$r,s$ 都在直和下相加，检测出 $[R],[k]$ 自由生成 $\mathbb Z^2$。用所有短正合列时，(1.2) 给 $[R]=2[k]$，于是由 $[k]$ 生成。维数将 $[k]$ 送到 $1$，故此群是 $\mathbb Z$。恒等函子从分裂结构到全部短正合结构，把坐标 $(r,s)$ 送到 $2r+s$。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**解答 2.1。** 选中间子空间 $U\subseteq k^2$，再选满态射 $p:U\twoheadrightarrow k$。若 $U$ 为一维，共有三个可能的子空间，因为 $\mathbb F_2^2$ 的三个非零向量分别各张成一条不同的线。每条线上到 $k$ 的非零映射唯一，贡献三条跨度。若 $U=k^2$，到 $k$ 的非零线性函数共有 $2^2-1=3$ 个，贡献三条。$U=0$ 不可能满射到 $k$。固定了包含 $U\hookrightarrow k^2$ 后，同中间空间的不同满态射无法由跨度等价认同，故总数为六。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**解答 2.2。** 拉回条件是 $q(x,y,z)=(0,t)$，所以 $x=0$ 且 $y=t$。拉回对象可识别为 $P'=\{(0,y,z):y,z\in k\}$，左腿把 $(0,y,z)$ 送到 $y$，右腿为包含 $P'\rightarrowtail k^3$。左腿的核是第三坐标轴。原来的复合则用第二坐标为零的平面，中间子空间和新的不同。跨度的等价必须固定右端并交换包含，所以不同的像子空间不能给同一态射。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**解答 2.3。** 左腿是到零的唯一映射，对 $k$ 的容许子空间只有 $0,k$，故两条边为 $u_k:0\leftarrow0\to k$、$v_k:0\leftarrow k\to k$，后者右腿为恒等。后接包含诱导的态射，计算复合时拉回箭头之一是 $1_k$，故中间空间仍为 $0$ 或 $k$。在右端 $k^2$ 中，对应的子对象就是零子空间和第一坐标轴。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**解答 2.4。** 若 $X\xleftarrow p U\xrightarrow i X$ 是跨度，$p$ 满射给 $\dim U\ge\dim X$，$i$ 单射给相反不等式。因此两者都是同构，跨度等价于 $X\xleftarrow{1_X}X\xrightarrow{ip^{-1}}X$。由命题 2.2，这些代表的复合是 $ip^{-1}$ 的通常复合，故自态射群为 $\operatorname{GL}(X)$。原范畴还含所有不可逆线性自映射，若 $X$ 非零，零映射就是一例。$X=0$ 时两边均只有恒等。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**解答 2.5。** $u_Z$ 的右腿为 $0\rightarrowtail Z$。为了后接 $p^!$，把 $Y\twoheadrightarrow Z$ 沿该右腿拉回。拉回是核 $X$，到 $Y$ 的投影是 $i$，到零的投影是 $X\twoheadrightarrow0$。因此复合的代表为 $0\xleftarrow{}X\xrightarrow{i}Y$。而 $v_X$ 的右腿是 $1_X$，与 $i_!$ 复合时拉回是 $X$，得到同一代表。于是 $p^!u_Z=i_!v_X$。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**解答 3.1。** 分类空间只有一个顶点，各群元素对应的边本身就是闭路。令边类为 $\ell_g$，其中 $\ell_1=1$。每个可复合对 $g,h$ 的三角形给 $\ell_{hg}=\ell_h\ell_g$。由边与三角形呈示，$g\mapsto\ell_g$ 是满同态 $G\to\pi_1$。将每个 $\ell_g$ 送回 $g$ 尊重同样的关系，给出它的逆，故 $\pi_1\cong G$。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**解答 3.2。** $f=i_!$ 的左腿为 $1_k$，核为零，所以 $L_f=1$，在维数同构中为 $0$。$g=q^!$ 的左腿为 $q:k^3\to k^2$，核为第三坐标轴，所以 $L_g=g_k$，值为 $1$。例题 2.3 算得 $gf$ 左腿的核也是第三坐标轴，因此 $L_{gf}=g_k$，值也是 $1$。有 $L_{gf}=L_gL_f$，它在 $\mathbb Z$ 中就是 $1=1+0$。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**解答 3.3。** 全部短正合列的结构中，(1.2) 加入关系 $[R]=2[k]$。比较同构将 $g_Rg_k^{-2}$ 送到 $[R]-2[k]=0$，故该闭路为单位元。分裂正合结构中，$d(M)=\dim_k(\varepsilon M)$ 是可加的不变量，故由命题 1.3 诱导 $K_0^{\rm rel}\to\mathbb Z$。它将 $[R]$ 送到 $1$，将 $[k]$ 送到 $0$。与比较同构的逆复合后，所给闭路被送到 $1$，所以不是单位元。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**解答 3.4。** 忘掉作用既保持逐个向量的核与商，也保持分裂列，故对两种结构都是正合函子。其目标关系群由向量空间维数辨认为 $\mathbb Z$，$R\mapsto k^2$、$k\mapsto k$。在分裂结构下，依 $([R],[k])$ 的坐标，同态为 $(a,b)\mapsto2a+b$，核为 $\{(a,-2a):a\in\mathbb Z\}$，由 $[R]-2[k]$ 生成。在全部短正合结构下，已有 $[R]=2[k]$ 且 $[k]$ 自由生成，忘却同态成为 $\mathbb Z$ 上的恒等，核为零。比较同构在这些函子下保持 $g_X$ 的构造，所以结果同样适用于基本群定义的 $K_0$。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**解答 3.5。** 由满态射型边的复合公式，$q^!p^!=(pq)^!$，左腿为 $pq(x,y,z)=x$，右腿为 $1_{k^3}$。$\ker q$ 是 $k^3$ 的第三坐标轴，$\ker(pq)$ 由第二、三坐标轴张成，$\ker p$ 是 $k^2$ 的第二坐标轴。正合列的第一条箭头是包含 $\ker q\to\ker(pq)$，第二条是 $q$ 的限制 $(0,y,z)\mapsto(0,y)$。三条边 $p^!$、$q^!$、$(pq)^!$ 对应闭路的值分别为 $1,1,2$，因为从左腿的核取维数得到这些数。复合的加法关系为 $2=1+1$。

</div>

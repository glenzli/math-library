# 第一章　群乘法怎样进入奇异同调

在圆群上，两条随参数变化的曲线可以逐点相乘。若第一条曲线取参数 $s$，第二条曲线取独立参数 $t$，乘积就在参数平面上变化。即使圆群中的元素可以交换，交换 $s$ 与 $t$ 也反转了参数平面的定向。把群乘法搬到同调上时，必须同时记录参数的维数、次序与定向。这个符号还会在比较“先群乘，再把结果复制两份”与“先各复制两份，再分别相乘”时出现。

## 1.1 奇异链外积为何带有符号

固定域 $k$。记 $C_p(X;k)$ 为拓扑空间 $X$ 的奇异 $p$-链空间，$H_p(X;k)$ 为其同调。写 $H(X)=\bigoplus_{p\ge0}H_p(X;k)$，以 $|a|$ 表示齐次类 $a$ 的次数。所有张量积均取在 $k$ 上，采用总次数 $|a\otimes b|=|a|+|b|$。乘积空间的不同括号通过保持因子顺序的标准同胚识别。

对奇异单形 $\sigma:\Delta^p\to X$ 和 $\gamma:\Delta^q\to Y$，将 $p$ 次横步 $X$ 和 $q$ 次竖步 $Y$ 排成一个字 $w$。这个字从网格顶点 $(0,0)$ 走到 $(p,q)$。沿路的网格顶点 $(i,j)$ 对应 $\Delta^p\times\Delta^q$ 的顶点 $(e_i,e_j)$。令 $\lambda_w:\Delta^{p+q}\to\Delta^p\times\Delta^q$ 按走过的顺序送各顶点，仿射延拓。定义

$$
\sigma\times\gamma
=\sum_w(-1)^{N(w)}(\sigma\times\gamma)_{\rm map}\circ\lambda_w,\qquad
N(w)=\#\{(i,j):i<j,\ w_i=Y,\ w_j=X\}.
$$

式中 $N(w)$ 计数一前一后的竖、横步对，$(\sigma\times\gamma)_{\rm map}$ 指空间映射 $(u,v)\mapsto(\sigma(u),\gamma(v))$。所得链属于 $C_{p+q}(X\times Y;k)$，并双线性延拓到链。以两个一维单形为例，字 $XY$ 的符号为正，$YX$ 的符号为负。两个对应的三角形正好给出定向的参数方形。

**引理 1.1（链外积、换位和结合）。** 对次数为 $p,q$ 的链 $c,b$，

$$
\partial(c\times b)=\partial c\times b+(-1)^p c\times\partial b.
$$

因此链外积给出同调外积 $a\times b\in H_{p+q}(X\times Y;k)$。对于连续映射 $f:X\to X'$、$g:Y\to Y'$ 和交换因子 $\tau:X\times Y\to Y\times X$，有

$$
(f\times g)_*(a\times b)=f_*a\times g_*b,\qquad
\tau_*(a\times b)=(-1)^{pq}b\times a.
$$

同调外积在三因子的标准识别下满足结合律，同一点空间的零次生成元外积构成单位。

**证明。** 只需先处理基单形。边界中的每项是删去路径的一个顶点，并乘以该顶点的交错边界符号。若所删中间顶点前后的两步方向不同，交换这两步所得的路径在删去对应顶点后给出完全相同的有序顶点列，但 $N(w)$ 奇偶性相反，故两项抵消。

若前后都是横步，删去的顶点坐标记为 $(i,j)$。把两步合并，得到删去第一单形第 $i$ 个顶点后的一条路径。合并使逆序对少了 $j$，边界符号是 $(-1)^{i+j}$，所以相比于合并后路径，留下 $(-1)^i$。相似地，若前后都是竖步，合并使逆序对少了 $p-i$，留下 $(-1)^{p+j}$。删首尾顶点时直接删去首末的一步。横步的两种边界符号仍分别是 $(-1)^0$、$(-1)^p$，竖步分别是 $(-1)^p$、$(-1)^{p+q}$，其中符号均指除去剩余路径本身的符号后所留的因子。每条低一维的路径可在所删单形顶点的相应位置唯一补回那一步或分裂那一段，故恰得到所列边界公式。维数为零的边界为零，也符合该式。

该公式保证周期与周期之积是周期。若将一个周期换成相差边界的周期，其外积也只相差边界，由同一公式可知，在第二因子换代表时乘补偿符号 $(-1)^p$ 即可。自然性直接来自逐项复合空间映射。交换两因子时，每个横步与竖步的前后关系反过来，所以交换前后的逆序对数和为 $pq$，得到换位公式。

对三个单形，将路径字改为三种步。无论先合并前两个因子再插入第三因子，还是先合并后两个因子再插入第一因子，每条三种步的路径恰出现一次，得到同一个仿射顶点映射。两侧符号都由三种步之间的总逆序数给出，因为每一级合并添加的是此前尚未计入的因子对。故结合律已在链级成立。当一个因子为一点空间的零单形时，路径没有这一种方向的步，外积在识别后一项且符号为正，给出单位。

**外部输入（域系数 Künneth 定理）。** 对任意空间 $X,Y$ 和域 $k$，上述外积给出自然的分次同构

$$
\kappa_{X,Y}:H(X)\otimes H(Y)\xrightarrow{\ \cong\ }H(X\times Y),\qquad
a\otimes b\longmapsto a\times b.
$$

第 $n$ 次的来源是 $\bigoplus_{p+q=n}H_p(X;k)\otimes H_q(Y;k)$。Haynes Miller 的 MIT 18.905 讲义第 25 讲定理 25.13 说明，覆盖零次通常同构的自然整系数链映射给出 Eilenberg–Zilber 链同伦等价。本节的链公式只用整数符号，因而可先在整系数上写出，且自然性与零次点对类符合该定理。链同伦恒等式在张量 $k$ 后仍成立，故域系数的链外积仍为链同伦等价。再用定理 25.15 和例 25.16 得到上面的同调同构。这里使用的是域系数情形，以便将对角映射的同调值读成张量，定理的链同伦证明留在来源中。[MIT 18.905 第 25 讲](https://ocw.mit.edu/courses/18-905-algebraic-topology-i-fall-2016/ef3c91132a201f4b7667ab0916c4b373_MIT18_905F16_lec25.pdf)

## 1.2 从五个空间映射读出五种运算

设 $G$ 为拓扑群，乘法 $m:G\times G\to G$ 与取逆 $\nu:G\to G$ 连续。记 $d:G\to G\times G$ 为对角映射，$e:\{\ast\}\to G$ 选取单位，$p:G\to\{\ast\}$ 为到一点的映射。令 $A=H(G)$。定义以下齐次度为零的运算。

$$
\begin{aligned}
\mu:A\otimes A\to A,\qquad
a\star b&=m_*(a\times b),\\
\eta:k\to A,\qquad \eta&=e_*,\\
\Delta:A\to A\otimes A,\qquad \Delta&=\kappa_{G,G}^{-1}d_*,\\
\varepsilon:A\to k,\qquad \varepsilon&=p_*,\\
S:A\to A,\qquad S&=\nu_* .
\end{aligned}
$$

这里将 $H(\{\ast\})$ 识别为集中在零次的 $k$，记 $1=\eta(1_k)$。$\star$ 称为 **Pontryagin 乘积**，是先外积到乘积空间的同调，再由群乘法推出。$\Delta$ 是余乘，$\varepsilon$ 是余单位，$S$ 稍后将满足反极方程。Pontryagin 乘积的输入在同调上，通常的杯积则是上同调上的运算。后面计算同调余乘时，一直使用空间对角 $d$ 与 $\kappa_{G,G}^{-1}$。

**命题 1.2（乘法和余乘法各自的恒等式）。** $\mu$ 结合且以 $1$ 为单位。$\Delta$ 余结合，以 $\varepsilon$ 为余单位，并且分次余交换。若 $G$ 为交换群，则 $\star$ 分次交换。

**证明。** 对齐次类 $a,b,c$，自然性和外积结合律将 $(a\star b)\star c$、$a\star(b\star c)$ 分别写成把 $a\times b\times c$ 沿 $m\circ(m\times\operatorname{id})$ 与 $m\circ(\operatorname{id}\times m)$ 推出。空间映射因群乘结合而相同。插入 $e$ 到任一边时得到恒等映射，利用外积的一点单位，便得 $1\star a=a=a\star1$。

空间对角满足 $(d\times\operatorname{id})d=(\operatorname{id}\times d)d$，两边都送 $g$ 到 $(g,g,g)$。用自然且结合的 Künneth 识别读取，即得 $(\Delta\otimes\operatorname{id})\Delta=(\operatorname{id}\otimes\Delta)\Delta$。同样，由两个投影复合对角均为恒等，得 $(\varepsilon\otimes\operatorname{id})\Delta=\operatorname{id}=(\operatorname{id}\otimes\varepsilon)\Delta$，其中用 $k\otimes A=A=A\otimes k$。交换空间因子后对角不变，而引理 1.1 使该换位在分次张量上成为

$$
\tau_{\mathrm{gr}}(a\otimes b)=(-1)^{|a||b|}b\otimes a.
$$

因此 $\tau_{\mathrm{gr}}\Delta=\Delta$。最后，对交换群有 $m\circ\tau=m$，应用同一个换位公式，得到 $a\star b=(-1)^{|a||b|}b\star a$。

交换群的条件对最后一条很重要。取离散拓扑的 $S_3$，零次同调以群元素的点类为基，乘积沿袭群乘法。按从右向左复合作用，$[(12)]\star[(23)]=[(123)]$，而 $[(23)]\star[(12)]=[(132)]$，它们是不同基元素，虽同为零次却不交换。

## 1.3 两个副本中的中间因子必须换位

对 $A\otimes A$，约定它的乘法为分次张量积乘法。对齐次 $u,v,a,b\in A$，公式为

$$
(u\otimes v)\cdot(a\otimes b)
=(-1)^{|v||a|}(u\star a)\otimes(v\star b).
$$

这里 $v$ 必须与 $a$ 交换才能分别乘上左右两对，故符号只由这两个中间因子的次数给出。这个乘法也可写成 $(\mu\otimes\mu)(\operatorname{id}\otimes\tau_{\mathrm{gr}}\otimes\operatorname{id})$，单位为 $1\otimes1$。结合律来自两种连乘移动同一批因子。例如对第三个齐次张量 $c\otimes d$，先乘前两项得到的符号指数是 $|v||a|+(|v|+|b|)|c|$，先乘后两项则为 $|b||c|+|v|(|a|+|c|)$，二者相等。

**定理 1.3（拓扑群同调的分次 Hopf 结构）。** 上述 $A$ 具有分次 Hopf 代数结构。精确而言，除命题 1.2 的结合、单位、余结合和余单位外，$\Delta,\varepsilon$ 都保持带单位的乘法，其中 $A\otimes A$ 用上述分次乘法，且

$$
\mu(S\otimes\operatorname{id})\Delta
=\eta\varepsilon
=\mu(\operatorname{id}\otimes S)\Delta.
$$

**证明。** 令 $\chi:G^4\to G^4$ 交换第二和第三因子。两种从 $G\times G$ 到 $G\times G$ 的操作满足

$$
d\circ m=(m\times m)\circ\chi\circ(d\times d).
$$

因为右端把 $(g,h)$ 依次送到 $(g,g,h,h)$、$(g,h,g,h)$、$(gh,gh)$，与左端相同。在 Künneth 识别下，自然性把 $d\times d$ 对应为 $\Delta\otimes\Delta$，引理 1.1 把 $\chi$ 对应为带 Koszul 符号的换位 $\operatorname{id}\otimes\tau_{\mathrm{gr}}\otimes\operatorname{id}$，而 $m\times m$ 对应为 $\mu\otimes\mu$。因此 $\Delta(a\star b)=\Delta(a)\cdot\Delta(b)$。

单位的对角为单位点对，故 $\Delta(1)=1\otimes1$。$p\circ m$ 和沿 $p\times p$ 到两点空间的积再识别成一点是同一个映射，故 $\varepsilon(a\star b)=\varepsilon(a)\varepsilon(b)$，且 $\varepsilon(1)=1_k$。这就给出双代数条件。最后，空间映射 $m(\nu\times\operatorname{id})d$ 与 $m(\operatorname{id}\times\nu)d$ 都把每个 $g$ 送到单位，即都等于 $e\circ p$。由自然性便得到所列的两条反极方程，因此 $S$ 是反极映射。

反演还能直接给出 $S$ 如何作用于乘积。空间等式 $\nu m=m(\nu\times\nu)\tau$ 中的换位在同调中带符号，故

$$
S(a\star b)=(-1)^{|a||b|}S(b)\star S(a).
$$

若 $F:G\to G'$ 为连续群同态，则 $F_*$ 保持这些结构。$F$ 分别与单位、乘法、取逆、到一点的映射交换，且 $(F\times F)d=dF$。将这些等式经外积自然性逐一搬到同调，即得 $F_*(a\star b)=F_*a\star F_*b$、$\Delta F_*=(F_*\otimes F_*)\Delta$，以及保持单位、余单位和反极的等式。

## 1.4 哪些类在余乘中只出现两项

若 $G$ 路径连通，则 $H_0(G;k)=k1$。因为任意两点之间的路径是一条奇异 $1$-单形，其边界是终点减起点，而到一点的映射使单位点类仍非零。对正次数的齐次 $a$，总次数要求 $\Delta(a)$ 的两端项分别属于 $A_{|a|}\otimes A_0$ 和 $A_0\otimes A_{|a|}$，余单位方程分别确定它们为 $a\otimes1$ 和 $1\otimes a$。

若一个正次数的类恰有 $\Delta(a)=a\otimes1+1\otimes a$，称它为**本原元**。将此式代入反极方程，并利用 $\varepsilon(a)=0$、$S(1)=1$，得 $S(a)+a=0$，即 $S(a)=-a$。在两端项之外仍可能有两个因子都为正次数的项。下面计算环面和 $SU(2)$ 时，先用次数识别哪些生成元本原，再用乘法兼容性推出积上的余乘。

## 习题

[查看本章题解](SOLUTIONS.md#第一章)

<div data-mb-exercise="ch01-ex01">

**练习 1.1（一个离散循环群）。** 令 $G=\mathbb Z/3\mathbb Z$ 带离散拓扑。以 $e_j=[j]\in H_0(G;k)$ 为点类，计算全部次数的同调，并写出 $e_i\star e_j$、$\Delta(e_j)$、$\varepsilon(e_j)$、$S(e_j)$。用这些式子直接检查左反极方程。

</div>

<div data-mb-exercise="ch01-ex02">

**练习 1.2（零次同调保留路径分支的乘法）。** 设 $G$ 为任意拓扑群，记 $\pi_0^{\mathrm{path}}(G)$ 为其路径分支集合。证明这些分支在群乘法下组成一个群，并证明 $H_0(G;k)$ 在 Pontryagin 乘法下与其群代数同构。确定分支对应的基元素的余乘和反极。

</div>

<div data-mb-exercise="ch01-ex03">

**练习 1.3（三因子的两个换位）。** 取齐次类 $a\in H_p(X;k)$、$b\in H_q(Y;k)$、$c\in H_r(Z;k)$。分别计算 $(x,y,z)\mapsto(z,x,y)$ 和 $(x,y,z)\mapsto(z,y,x)$ 将 $a\times b\times c$ 送到的类，写出符号。

</div>

<div data-mb-exercise="ch01-ex04">

**练习 1.4（本原元的分次交换子）。** 设 $a,b$ 为正次数的本原元，次数分别为 $p,q$。计算 $\Delta(a\star b)$，并证明 $a\star b-(-1)^{pq}b\star a$ 是本原元。再用反演的分次公式计算 $S(a\star b)$。

</div>

<div data-mb-exercise="ch01-ex05">

**练习 1.5（幂映射在本原元上的效果）。** 对拓扑群 $G$ 和整数 $n$，令 $P_n(g)=g^n$，$P_0$ 为常值单位映射。若 $a$ 为正次数本原元，证明 $(P_n)_*(a)=n a$。用连续映射的自然性，也把非交换群的情形包含在证明内。

</div>

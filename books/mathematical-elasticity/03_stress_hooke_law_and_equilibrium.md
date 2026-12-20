# 第三章　线弹性应力与平衡方程

把一根细橡胶条轻轻拉长。若中段伸长得很均匀，那么沿着橡胶条走过相同的距离，位移的增量也几乎相同。有人也许会想：既然位移的斜率不再变化，这个形状就能自行保持。可只要松开两端，橡胶条就会缩回去。原先的伸长并非不需要力，而是维持它的力由夹具施加在端部。可见，只检查材料内部，还不能判断一个形状能否保持。前面已经能从位移算出小应变，再由小应变算出弹性能。现在让位移发生一点试探性的变化：先只在内部动一动，再让变化延伸到没有夹住的表面。同一笔能量账，会给出两种不同的平衡条件。

## 3.1 从能量的变化率读出应力

本章讨论三维均匀各向同性材料的小变形模型。位置、体积、面积和法向量都按未变形构形取。沿用定义 1.5 的位移梯度与小应变约定：对可微的位移场 $u$，取 $(\nabla u)_{ij}=\partial_j u_i$，于是
$$
e(u)=\frac{\nabla u+(\nabla u)^T}{2},
\qquad \operatorname{tr}e(u)=\operatorname{div}u.
$$

记 $\operatorname{Sym}(3)$ 为实对称 $3\times3$ 矩阵的空间，$A:B=\sum_{i,j}A_{ij}B_{ij}$，$|A|^2=A:A$。记定义 2.2 的三维各向同性能量密度为 $W$，沿用其 Lamé 系数约定：
$$
W(E)=\mu |E|^2+\frac{\lambda}{2}(\operatorname{tr}E)^2,
\qquad E\in\operatorname{Sym}(3),
$$
其中 $\lambda,\mu$ 为实常数。令 $E_0=E-\frac13(\operatorname{tr}E)I$，其中 $I$ 是单位矩阵。第二章的式 (2.1) 在三维给出
$$
W(E)=\mu|E_0|^2+\frac{3\lambda+2\mu}{6}(\operatorname{tr}E)^2.
$$
由定理 2.8，严格正定的条件恰为 $\mu>0$、$3\lambda+2\mu>0$，并不要求 $\lambda>0$。驻值与平衡的等价不依赖正定性；下一步用严格正定性刻画极小位移之间的差。

**定义 3.1（线弹性应力）。** 对每个 $E\in\operatorname{Sym}(3)$，它的应力是满足下式的对称矩阵 $\sigma(E)$：对所有 $H\in\operatorname{Sym}(3)$，
$$
\left.\frac{d}{ds}W(E+sH)\right|_{s=0}=\sigma(E):H.
$$
位移 $u$ 的应力场记作 $\sigma[u](x)=\sigma(e(u)(x))$。

这里取的是能量对**应变增量**的变化率，而不是对位移本身的变化率。直接展开二次式，得到
$$
W(E+sH)-W(E)
=s\bigl(2\mu E:H+\lambda\operatorname{tr}E\,\operatorname{tr}H\bigr)+s^2W(H).
\tag{3.1}
$$
由 $I:H=\operatorname{tr}H$ 可知，满足定义的矩阵是
$$
\sigma(E)=2\mu E+\lambda\operatorname{tr}E\,I.
$$
若有两个对称矩阵满足定义，取 $H$ 为它们的差，就得到这个差的平方范数为零。应力因此唯一。这里的因子 $2$ 来自对 $\mu|E|^2$ 求导。

## 3.2 一次分部积分，两种平衡条件

夹具上的位移是已知的，所以试探时必须保持它不变。另一部分边界则可以给定表面力，把位移留给方程来决定。自由表面就是给定表面力为零的情形。

**定义 3.2（总势能与驻值）。** 设 $\Omega\subset\mathbb R^3$ 是非空、有界、连通的开集，边界为 $C^2$，外单位法向量为 $n$。边界上的 $\Gamma_D,\Gamma_N$ 互不相交且相对开，未覆盖部分的表面积为零，允许其中一块为空。给定固定的连续向量场：$\overline\Omega$ 上的体力密度 $f$、$\overline{\Gamma_D}$ 上的位移 $g$、$\overline{\Gamma_N}$ 上的牵引密度 $t$。这里的密度分别按单位体积和单位面积计，载荷不随试探位移而变。

可容许位移是满足 $u|_{\Gamma_D}=g$ 的 $u\in C^2(\overline\Omega;\mathbb R^3)$，这里要求各阶导数直到二阶都连续延及边界。允许的扰动 $v$ 同样属于 $C^2(\overline\Omega;\mathbb R^3)$，但满足 $v|_{\Gamma_D}=0$。总势能为
$$
\Pi[u]=\int_\Omega \bigl(W(e(u))-f\cdot u\bigr)\,dx
       -\int_{\Gamma_N}t\cdot u\,dS.
$$
若对每个允许的 $v$，首变分 $\delta\Pi[u](v)=\left.\frac{d}{ds}\Pi[u+sv]\right|_{s=0}$ 都为零，就称 $u$ 为总势能的驻值位移。

**命题 3.3（平衡方程与自然牵引条件）。** 设 $\Omega$ 是三维非空有界连通开集，边界为 $C^2$；$\Gamma_D,\Gamma_N$ 相对开、互不相交，且余集的表面积为零。设 $f,g,t$ 分别在 $\overline\Omega,\overline{\Gamma_D},\overline{\Gamma_N}$ 上连续且固定，$\lambda,\mu$ 为常数。对任一满足 $u|_{\Gamma_D}=g$ 的 $u\in C^2(\overline\Omega;\mathbb R^3)$，$u$ 是定义 3.2 中的驻值位移，当且仅当
$$
\begin{cases}
\operatorname{div}\sigma[u]+f=0 & \text{在 }\Omega,\\
\sigma[u]n=t & \text{在 }\Gamma_N.
\end{cases}
\tag{3.2}
$$
这里矩阵场的散度按行取，即 $(\operatorname{div}\sigma)_i=\sum_j\partial_j\sigma_{ij}$。本命题不要求能量正定。

**证明。** 小应变对位移是线性的。把式 (3.1) 用于 $E=e(u)$、$H=e(v)$，总势能就成为 $s$ 的二次多项式；取一次项得到
$$
\delta\Pi[u](v)=\int_\Omega\bigl(\sigma[u]:e(v)-f\cdot v\bigr)\,dx
               -\int_{\Gamma_N}t\cdot v\,dS.
\tag{3.3}
$$
按定义 3.1，应力是对称的，故它与 $\nabla v$ 的反对称部分内积为零，从而 $\sigma[u]:e(v)=\sigma[u]:\nabla v$。暂记 $\sigma=\sigma[u]$。乘积法则给出
$$
\operatorname{div}(\sigma^T v)
=(\operatorname{div}\sigma)\cdot v+\sigma:\nabla v.
$$
对有界 $C^2$ 区域，散度定理把 $C^1$ 向量场的体内散度积分化为其外向通量积分。这里 $\sigma^Tv$ 到边界为 $C^1$，通量是 $(\sigma^Tv)\cdot n=v\cdot(\sigma n)$。在 $\Gamma_D$ 上 $v=0$，遗漏的边界集合又是零表面积的，因此
$$
\delta\Pi[u](v)
=-\int_\Omega(\operatorname{div}\sigma[u]+f)\cdot v\,dx
+\int_{\Gamma_N}(\sigma[u]n-t)\cdot v\,dS.
\tag{3.4}
$$

先用支集完全位于 $\Omega$ 内的光滑扰动。若体内残差 $\operatorname{div}\sigma[u]+f$ 在某点非零，取其在该点的值为常向量 $c$。由连续性，残差与 $c$ 的内积在一个小球内为正。取 $v=\varphi c$，其中 $\varphi$ 非负、光滑、支集在该小球内且在中心附近为正，就会使式 (3.4) 的体积分非零。故驻值要求体内残差处处为零。

再设边界残差 $r=\sigma[u]n-t$ 在某个 $p\in\Gamma_N$ 非零。因为 $\Gamma_N$ 相对开，可以取一个以 $p$ 为中心的小球，使球内遇到的边界都在 $\Gamma_N$ 上，并且 $r\cdot r(p)>0$。取环境空间中的光滑函数 $\varphi\ge 0$，支集在此球内且在 $p$ 附近为正。将 $v=\varphi r(p)$ 限制到 $\overline\Omega$，它就在 $\Gamma_D$ 上为零。球内的边界是局部光滑曲面，$\varphi$ 为正的那片有正表面积，故式 (3.4) 的边界积分严格为正，矛盾。于是 $r=0$。反过来，若式 (3.2) 成立，式 (3.4) 的两项都为零，$u$ 就是驻值位移。

边界项说明，外法向为 $n$ 的面上，牵引是向量 $\sigma[u]n$，不一定与 $n$ 同向。它只在 $\Gamma_N$ 上由给定的 $t$ 指定。在 $\Gamma_D$ 上，扰动为零，分部积分并未要求牵引为零。

还可以把体内方程写成只含位移的形式。由定义 3.1 后的应力公式及二阶混合偏导的可交换性，
$$
\begin{aligned}
(\operatorname{div}\sigma[u])_i
&=\mu\sum_j\partial_j(\partial_j u_i+\partial_i u_j)
  +\lambda\partial_i\operatorname{div}u\\
&=\mu\Delta u_i+(\lambda+\mu)\partial_i\operatorname{div}u.
\end{aligned}
$$
因此常系数下的位移方程是
$$
\mu\Delta u+(\lambda+\mu)\nabla\operatorname{div}u+f=0.
\tag{3.5}
$$

## 3.3 球面受压：只验体内方程够吗

**例题 3.4（均匀外压下的球）。** 设 $\Omega=B_1(0)$ 为单位球，$\Gamma_D=\varnothing$，$\Gamma_N=\partial\Omega$，$f=0$，并给定牵引 $t=-pn$，其中 $p>0$ 为常数。设 $\mu>0$、$3\lambda+2\mu>0$，求一个平衡位移。

**解。** 试取把各个方向按同一比例缩放的位移 $u(x)=ax$。它的小应变为 $aI$，应力为 $(3\lambda+2\mu)aI$。应力是常矩阵，所以体内散度为零。球面上要有 $\sigma[u]n=-pn$，只需取
$$
a=-\frac{p}{3\lambda+2\mu}.
$$
这个位移满足命题 3.3 的两个条件。由于 $a<0$，位移朝向球心。作为小变形的物理近似，还要求 $|a|=p/(3\lambda+2\mu)$ 足够小；线性方程本身没有在这一步限制 $p$。

**反例 3.5（体内平衡而自由面不平衡）。** 保留例题 3.4 中的位移、材料和零体力，把整个球面改为自由表面，即令 $t=0$。体内方程仍成立，却不能维持原位移：在式 (3.4) 中取允许的扰动 $v(x)=x$，因为单位球面上 $n=x$，便得到
$$
\delta\Pi[u](v)=-p\int_{\partial\Omega}1\,dS\ne 0.
$$
如果反过来用夹具固定整个球面，取 $\Gamma_D=\partial\Omega$、$\Gamma_N=\varnothing$，并给定 $g(x)=ax$，同一个位移又是驻值位移。此时命题 3.3 只须检查体内方程；非零的 $\sigma[u]n=-pn$ 是维持这个位移所需的约束反力。

## 3.4 刚体位移与能量极小

给球的位移加上一个常向量，不会改变它的小应变。还有哪些位移可以加上去，却不改变任何地方的应变？

**命题 3.6（零小应变的位移）。** 设 $\Omega\subset\mathbb R^3$ 是非空连通开集，$v\in C^2(\Omega;\mathbb R^3)$。则 $e(v)=0$ 在 $\Omega$ 内成立，当且仅当存在常向量 $a\in\mathbb R^3$ 和常矩阵 $A\in\mathbb R^{3\times3}$，使得
$$
v(x)=a+Ax\quad(x\in\Omega),\qquad A^T=-A.
$$
这种位移称为无穷小刚体位移。

**证明。** 展开 3.1 节的小应变分量式，并交换连续的二阶混合偏导，得到
$$
\partial_j\partial_k v_i
=\partial_k e(v)_{ij}+\partial_j e(v)_{ik}-\partial_i e(v)_{jk}.
$$
右边展开后，含 $v_j$、$v_k$ 的项分别相消，含 $v_i$ 的两个半项相加。因此 $e(v)=0$ 时，所有二阶偏导都为零。各一阶偏导沿任一内含小球中的线段都不变，故局部为常数，再由连通性知它们在全域为常数。记 $\nabla v=A$，对 $v-Ax$ 再用同一论证，得 $v-Ax=a$。零应变要求 $A+A^T=0$。反过来，$a+Ax$ 在 $A^T=-A$ 时小应变为零，见命题 1.9。

在三维，取 $\omega=(A_{32},A_{13},A_{21})$，便有 $Ax=\omega\times x$。这是转动的一阶位移，不是任意有限转动。推广例题 1.10 的二维计算，若 $R^TR=I$，位移 $(R-I)x$ 的小应变满足 $2e=R+R^T-2I=-(R-I)^T(R-I)$，只有在 $R=I$ 时才为零。

**命题 3.7（极小位移与唯一性）。** 取非空有界连通的三维 $C^2$ 区域，边界分为相对开且互不相交的 $\Gamma_D,\Gamma_N$，余集的表面积为零。取定义 3.2 中的固定连续数据 $f,g,t$ 和满足 $u|_{\Gamma_D}=g$ 的 $C^2(\overline\Omega;\mathbb R^3)$ 可容许类。若常数 $\lambda,\mu$ 满足 $\mu>0$、$3\lambda+2\mu>0$，则任一驻值位移 $u$ 都是全局极小位移。可容许位移 $w$ 也是全局极小位移，当且仅当 $w-u$ 是无穷小刚体位移。若 $\Gamma_D$ 非空，则驻值位移至多一个。

**证明。** 对任一可容许的 $w$，差 $v=w-u$ 是允许的扰动。式 (3.1) 在 $s=1$ 时给出精确等式
$$
\Pi[w]-\Pi[u]=\delta\Pi[u](v)+\int_\Omega W(e(v))\,dx.
$$
第一项因驻值而为零。由 3.1 节的正定条件，积分非负；如果 $e(v)$ 在内点非零，连续性保证被积函数在一个内含小球内严格为正。故等号成立恰好是 $e(v)=0$，再用命题 3.6 得到所述刚体位移。

若 $\Gamma_D$ 非空，它包含一个曲面小片。这一小片在局部图形的底平面上的投影含开圆盘，所以可在片上选三个不共线的点。由连续性，$v=a+Ax$ 在这三点都为零，故 $A$ 同时消去两个线性无关的点差向量。写 $Ax=\omega\times x$，非零的 $\omega$ 只能消去与它平行的向量，因此 $\omega=0$，进而 $a=0$。任意两个驻值都为极小位移，因而只能相同。

## 3.5 没有夹具时，载荷必须自平衡

若整个表面都给的是牵引，平移和无穷小转动都是允许的试探。弹性能对此没有变化，所以外力也不能在这些方向上做净功。

**命题 3.8（纯牵引的载荷条件）。** 设 $\Omega\subset\mathbb R^3$ 为非空有界连通的 $C^2$ 区域，$\Gamma_D=\varnothing$，$\Gamma_N=\partial\Omega$。取常数 $\lambda,\mu$ 以及分别在 $\overline\Omega$ 和 $\partial\Omega$ 上固定连续的向量场 $f,t$。若存在 $C^2(\overline\Omega;\mathbb R^3)$ 驻值位移，则合力 $F$ 与关于坐标原点的合力矩 $M$ 都必须为零：
$$
F=\int_\Omega f\,dx+\int_{\partial\Omega}t\,dS=0,\qquad
M=\int_\Omega x\times f\,dx+\int_{\partial\Omega}x\times t\,dS=0.
$$

**证明。** 任取常向量 $a,\omega$，令 $v(x)=a+\omega\times x$。由命题 3.6，$e(v)=0$。将它代入式 (3.3)，用 $f\cdot(\omega\times x)=\omega\cdot(x\times f)$，边界项同理，得到 $\delta\Pi[u](v)=-a\cdot F-\omega\cdot M$。分别让 $a$ 和 $\omega$ 任意变化，驻值条件就要求 $F=M=0$。这给出的是光滑解的必要条件，并未断言满足它们就存在光滑解。

## 习题

[查看本章题解](SOLUTIONS.md#第三章)

<div data-mb-exercise="ch03-ex01">

**练习 3.1（剪切与截面牵引）。** 取 $\lambda=-1$、$\mu=2$，位移为 $u(x)=(\gamma x_2,0,0)$，其中 $\gamma\ne 0$ 为常数。沿用例题 2.4 的剪切计算，验证三维能量严格正定，并求 $e(u)$、$\sigma[u]$ 和 $W(e(u))$。记 $\mathbf e_i$ 为标准基向量，分别求法向为 $\mathbf e_2$、$\mathbf e_3$ 和 $(\mathbf e_1+\mathbf e_2)/\sqrt2$ 的截面上的牵引。

</div>

<div data-mb-exercise="ch03-ex02">

**练习 3.2（为给定位移配载荷）。** 在单位球内取满足 $\mu>0$、$3\lambda+2\mu>0$ 的常数 Lamé 系数。令 $\Gamma_D$ 为开上半球面，$\Gamma_N$ 为开下半球面。在 $\Gamma_D$ 上将位移固定为 $u(x)=(x_1^2,0,0)$ 的边界值。求使这个 $u$ 成为驻值位移所需的体力 $f$ 和 $\Gamma_N$ 上的牵引 $t$，用式 (3.5) 复核体力的符号，并判断极小位移是否唯一。

</div>

<div data-mb-exercise="ch03-ex03">

**练习 3.3（合力为零仍然不够）。** 在单位球上取纯牵引边界，体力为零，球面上的牵引为 $t(x)=b\times x$，其中 $b$ 是固定的非零向量。证明合力为零而合力矩非零，并找出一个允许的扰动，直接说明不存在驻值位移。

</div>

<div data-mb-exercise="ch03-ex04">

**练习 3.4（只固定法向位移）。** 在单位球内取严格正定的 Lamé 系数。改用约束 $u\cdot n=0$，但不限制切向位移；仍取 $C^2$ 位移。没有体力或给定的牵引功，总势能就是 $\int_\Omega W(e(u))\,dx$。推出驻值的体内方程和自然边界条件，并求所有极小位移。

</div>

<div data-mb-exercise="ch03-ex05">

**练习 3.5（正定条件的临界值）。** 在单位球内取 $\mu>0$、$\lambda=-2\mu/3$，且无体力，整个球面自由。对固定的非零向量 $b$，考虑 $u_1(x)=x$ 和 $u_2(x)=2(b\cdot x)x-|x|^2b$。分别求两者的小应变和应力。它们是否都是极小位移？是否为无穷小刚体位移？

</div>

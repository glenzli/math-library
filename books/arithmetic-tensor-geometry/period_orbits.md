# 第十四章　从算术轨道到周期关系

周期矩阵由代数微分形式与拓扑循环配对得到。一个在这张矩阵上成立的
多项式关系，如果也在它的整条算术轨道上成立，就必须容纳该轨道的维数。
要实施这个想法，需要先在同一个有限层上控制若干轨道行的共同核，再说明
核信息在还原到有理坐标时留下了什么。

## 14.1 模 $2^m$ 的行能看见多少

令 $L$ 是秩 $q$ 的自由 $\mathbb Z_2$ 模，$e_i\in L^\vee$（$1\le i\le q$）
的张成在 $L^\vee$ 中有指数 $2^\nu$。将这些行一起看成映射 $A$，则它模
$2^m$ 后的核至多有 $2^\nu$ 个元素。事实上 Smith 因子的阶为
$a_1,\ldots,a_q\ge0$，$\sum_i a_i=\nu$。每个因子 $2^{a_i}$ 的核大小为
$2^{\min(a_i,m)}$。因而对 $L/2^mL$ 的任意子群 $\Delta$，

$$
\ln|\Delta|\le \nu\ln2+\sum_{i=1}^q\ln |e_i(\Delta)|.
$$

这是因为 $\Delta$ 的元素数为共同核与联合像的元素数之积，而联合像
包含于各像的直积。逐行在不同的 $\Delta$ 上量像，得不到这个不等式。

设 $\Gamma$ 是相容呈示在 $\mathbb Z_2$ 格上的算术像，$e$ 是一个整行。
若轨道行张成一个满的子格，可在轨道本身中取一组格基。先在该子格模
$2$ 的商中取一组独立的轨道像，再用 Nakayama 引理。注意这里模化的是
轨道**子格本身**，所以即使它在大格中有指数，选出的代表仍构成这一子格
的基。为了让 $e_i=e g_i$ 与 $e$ 在不同嵌入中变成同一个试验，模 $2^m$
记下原格的 $r$ 条基向量。标记在算术像下最多有 $2^{mr^2}$ 种。
在固定定义域点上，取包含这些有限层数据的 Galois 扩域，每种出现标记的
原像是一个稳定子的陪集，故相对权重至少 $2^{-mr^2}$。
换到 $g_i$ 的标记时，$e_i$ 沿 $g_i$ 运送成 $e$，因为
$e_i g_i^{-1}=e$。在不超过 $m$ 位的每个子带上，这是逐项的同余等式。
第十三章的同时性用于把这些相同的算术指令同时搬到测量结果上。

## 14.2 用有限测量判定共同核

一个相容呈示系统由有限个光滑代数簇、光滑对的上同调及 Tate 对象，
经和、张量积和子商得到。其 Betti 混合霍奇结构、代数 de Rham 滤过
和算术 $\mathbb Q_2$ 系统必须在共同的模型上具有相容比较。对数域点
处的系统 $U$，写 $c_U:U_B\otimes\mathbb C\longrightarrow
U_{\rm dR}\otimes\mathbb C$ 为 Betti 到 de Rham 比较。
令 $G$ 为二进算术像的 Zariski 闭包的恒等分量，起初在 $\mathbb Q_2$ 上取。

**外部输入（实际轨道估计）。** 在周期原稿 §6 的相容呈示、固定扩域与
Hodge 比较条件下，若整 Betti 行 $e$ 的高度为 $k^{o(1)}$，其算术轨道
的 $\mathbb Q_2$ 张成由一个有低高度基的有理空间给出，整轨道子格在
饱和格中的指数至多 $k^{o(1)}$。固定点和固定行是本节用于坐标下降的版本。
原稿用模 $2^m$ 后的消失字符测量该指数，另需生成横截滤过的定理。
[Actual orbit estimate，周期原稿 §6][period-source]

**外部输入（线滤过的大小和同批测量）。** 采用同一原稿 §§5–7 的传输
条件。对代数 de Rham 向量 $v$，可将 $\ell=\mathbb Cc_U^{-1}v$ 作
活动线，以任意固定次数 $n>0$ 增加其滤过。记 $a$ 为权与 Hodge 指标的
绝对值上界，$R$ 为足以含此滤过的数字带半宽。若一行杀掉 $\ell$，
在接收群中该行的推前大小至多 $2R+3a$。若在一个有理算术稳定的饱和
商中 $\ell$ 存活，该商的推前状态大小至少
$2Rq-3aq+2\eta_0 n$，其中 $q$ 为商维数，$\eta_0>0$ 是所用指数区间的
活动长度下界。后一条是原稿用辅助的单指数休眠滤过，从下方比较商状态
所得的估计。它适用于只稳定于算术作用的核。测量可对固定的有限行及各子带
作一次选择，分带的同行推前大小之和至多全带推前大小。
[Period orbit bound 的线滤过与推前估计，周期原稿 §7][period-source]

从这两条输入可以给出共同核论证本身。设 $e(c_U^{-1}v)=0$。令
$K_e$ 为轨道行的共同核，由第一个输入知它有有理定义。
若 $\ell$ 在 $U_B/K_e$ 存活，取商格并选 $q$ 个轨道行基。在固定点，
该整行格的指数为固定数；即使使用随 $k$ 变化的估计，
$\nu\ln2=o(\ln k)$ 也足够。将全带分成固定个数的子带，使每带位数
不超过算术标记的深度。每带上的共同核损失除以信号单位后趋零。
前节的共同核不等式于是把大小控制为 $q$ 个行像大小的和。
在接收群中每行都被运回原行 $e$，而 $e$ 杀掉 $\ell$。同时传输及
分带求和给上界 $(2R+3a)q$。同一个参考群中的商状态又有
$2Rq-3aq+2\eta_0 n$ 的下界。取 $n>3aq/\eta_0$ 导出矛盾。
所以 $\ell$ 在共同核内，等价于所有轨道行都杀掉 $c_U^{-1}v$。
这个论证解释了为何不必将 $K_e$ 先提升为一个 Hodge 子结构。

## 14.3 多项式关系的下降

**定理 14.2（周期关系的轨道推论）。** 对满足上述相容呈示及轨道输入的 $U$，群 $G$ 在 Betti 标记
中由 $\mathbb Q$ 定义，且每个在 $c_U^{-1}$ 消失的代数系数多项式也在
$G(\mathbb C)c_U^{-1}$ 上消失。因此
$\operatorname{trdeg}_{\overline{\mathbb Q}}\overline{\mathbb Q}(c_U)\ge\dim G$。

**证明。** 先经有限基域扩张，使二进像在连通分量内且 Zariski 稠密。
给定次数 $d$，取 $U^\vee$ 的 $0,\ldots,d$ 次张量幂的直和，再为每个
基向量各取一个副本。对这批基向量的整元组应用轨道张成的下降。它的轨道向量
同时列出 $(g^{-\mathsf T})^{\otimes j}$ 的各坐标。对元组的线性坐标取
湮灭子，线性形式在这些坐标上的求值正好穷尽次数至多 $d$ 的多项式。
因为元组的轨道张成有理，消失多项式空间逐次数下降到 $\mathbb Q$。
在行列式处局部化并取逆转置，均在 $\mathbb Q$ 上定义，所得群即 $G$。

把一个多项式关系写成行求值。每个单项式用 $U$ 的相应张量幂，并以代数系数
乘上所选 de Rham 基向量。把所有幂在直和里合起，用对应的整 Betti 行读出。
共同核结论适用于这个相容呈示的新系统，所以关系在所有 $g c_U^{-1}$ 上消失。
在可逆矩阵空间内右乘 $c_U^{-1}$ 是代数同构，轨道的维数为 $\dim G$。
所有关系定义的代数闭包维数等于比较系数的超越次数。取逆不改变生成的域。
故得不等式。证毕。

## 14.4 一条回路和若干路径

设 $p_1,\ldots,p_s$ 是不同的奇素数，并任选从 $1$ 到 $p_i$ 的路径。
记 $\theta=2\pi i$，$\ell_i=\int_1^{p_i}du/u$（沿所选路径）。
相对同调 $H_1(\mathbb G_m,\{1,p_i\};\mathbb Q)$ 是相容呈示的一个例子，
来自曲线与端点的正合列

$$
0\longrightarrow\mathbb Q(1)\longrightarrow
 H_1(\mathbb G_m,\{1,p_i\};\mathbb Q)
 \longrightarrow \mathbb Q(0)\longrightarrow0.
$$

回路和路径给 Betti 基。de Rham 坐标分别读 $du/u$ 的积分和边界，
因此比较矩阵为 $\begin{pmatrix}\theta&\ell_i\\0&1\end{pmatrix}$。
同时保留各路径和一条 Tate 线。Galois 在回路上乘二进圆分特征 $\chi$，
在第 $i$ 条路径上加 $b_i$ 倍回路。模 $N=2^j$ 的 $b_i$ 可由
$u\mapsto u^N$ 的提升读出。若 $\rho_i$ 是沿路径得到的 $N$ 次根，
则 $\sigma\rho_i/\rho_i=\zeta_N^{b_i(\sigma)}$。回路绕一圈的提升乘
$\zeta_N$，所以这是同一个有限层读数。[Schanuel 原稿 §3][schanuel-source]

取 $F=\mathbb Q(\mu_{2^\infty})$。$p_i$ 处的归一化离散赋值延至 $F$ 后，
因二幂圆分扩张在奇素数处不分歧，仍有整数值群，且
$v_{p_i}(p_j)=\mathbf 1_{i=j}$。若 $\prod_i p_i^{a_i}$ 在 $F$ 中为
$N$ 次幂，每个 $a_i$ 都可被 $N$ 整除。因此这些素数在
$F^\times/(F^\times)^N$ 中生成 $(\mathbb Z/N)^s$。经典 Kummer 对偶给出
$F(\rho_i:i\le s)/F$ 的 Galois 群为其到 $\mu_N$ 的字符群，
所以全部 $N$ 进平移都实现。有限层相容后，二进算术像含有整个平移群的
Zariski 稠密子群。对圆分作用，$\chi$ 的像无限，故在乘法群中 Zariski
稠密。整个像的 Zariski 闭包因而是
$\mathbb G_m\ltimes\mathbb G_a^s$。这些矩阵乘法的参数是一个非零缩放
和 $s$ 个平移，维数为 $s+1$。[Kummer 配对与周期的有限层识别][schanuel-source]

比较矩阵及其逆的条目生成的域为
$\overline{\mathbb Q}(\theta,\ell_1,\ldots,\ell_s)$。定理 14.2 给这个
域的超越次数至少 $s+1$，于是这些周期代数独立。对一般代数端点，
须以 Kummer 指数估计处理也可能是单位的端点。
若某个端点超越，路径数据需在一个代数族上变化。此时原稿另用邻近分支的
代数特化、轨道平均消失阶估计和指数图的切触论证。
[$\mathbb G_m$ 上的对数与一般端点，Schanuel 原稿 §§3–7][schanuel-source]

**外部输入（复 Schanuel）。** 对 $\mathbb Q$ 线性独立的
$z_1,\ldots,z_s\in\mathbb C$，有
$\operatorname{trdeg}_{\mathbb Q}\mathbb Q(z_i,e^{z_i}:1\le i\le s)\ge s$。
取 $z_1=1,z_2=i\pi$，两者有理线性独立，指数为 $e,-1$，而乘 $i$
及添加代数数不改变超越次数，故 $e,\pi$ 代数独立。
[复 Schanuel 主定理][schanuel-source]

## 习题

<div data-mb-exercise="period-orbit-torus">

**习题 14.1。** 假设一个二阶比较矩阵 $C$ 的多项式关系在全对角环面
$\{\operatorname{diag}(a,b):ab\ne0\}$ 的左轨道上保持。假定 $C$ 可逆，
求其条目域的超越次数下界。

</div>

<div data-mb-exercise="period-smith-loss">

**习题 14.2。** 设 $e_1=(1,0)$、$e_2=(1,8)$ 是 $\mathbb Z_2^2$
上的两行。计算 $A=(e_1,e_2)$ 模 $2^m$ 的共同核大小，分别给出 $m\le3$
和 $m>3$ 的结果。解释为何不能把每行的像大小直接相乘，作为联合像大小。

</div>

[period-source]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/paper.pdf
[schanuel-source]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Schanuels-conjecture-December-11-2026/paper.pdf

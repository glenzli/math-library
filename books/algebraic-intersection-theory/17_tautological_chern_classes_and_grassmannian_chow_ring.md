# 第十七章　两种平面循环与 Grassmann 概形的 Chow 环

在四维的 Grassmann 概形里，“所有经过一点的直线”和“所有躺在一个平面内的直线”，各自都形成一个射影平面。它们维数相同，遇到的交叉却很不同。任选两点，只有一条直线经过它们；任选两个不同的平面，也只有一条直线同时躺在其中；但若点不在指定平面，第三种混合条件就根本没有解。这三种计算经由局部方程得到三个精确的交叉数，正好能检出 Chow 环里余维二的全部关系。其余各次由两张自然的秩二向量丛控制。

## 17.1　一张丛管包含，另一张管被包含

本章取代数闭域 $k$，$V=k^4$，$X=\mathrm{Gr}_k(2,V)$。沿用[第 10.4 节](10_zero_cycle_localization_and_closed_point_degrees.md#104-循环如何记下正维分量)的维数记法，并设 $\mathrm{CH}^i(X)=\mathrm{CH}_{4-i}(X)$。后面用[定理 10.6](10_zero_cycle_localization_and_closed_point_degrees.md#105-开集上的循环与关系怎样延到整体)把仿射胞腔的类延为闭包；[命题 10.8](10_zero_cycle_localization_and_closed_point_degrees.md#107-仿射直线如何拉回循环)给出仿射空间上只有顶维循环群。零循环的次数由第 10.1 节给出。

**外部输入（Chow 交叉乘法及 Chern 类）。** 光滑射影概形上的 Chow 群按余维分次，有交叉乘法。这里在几组光滑子概形的横交处使用概形交，每个横交分量的系数为一。对向量丛的短正合列 $0\to E'\to E\to E''\to0$，有 $c(E)=c(E')c(E'')$。若秩 $r$ 丛 $E$ 的截面由局部正则序列切出余维 $r$ 的零概形 $Z$，则 $c_r(E)\cap[X]$ 等于 $Z$ 的基本循环推入 $X$ 的类。前一事实用来读取两平面的乘积，后两项用于重言丛和商丛。 [Chow 环](https://stacks.math.columbia.edu/tag/0B0G) · [Chern 类的短正合列公式](https://stacks.math.columbia.edu/tag/02UI) · [正则截面公式](https://stacks.math.columbia.edu/tag/0FA9)

令 $S$ 是纤维为当前二维子空间 $P$ 的重言子丛，$Q$ 是纤维为 $V/P$ 的商丛。令
$$
0\longrightarrow S\longrightarrow V\otimes_k\mathcal O_X
 \longrightarrow Q\longrightarrow0,\qquad
h=c_1(S^\vee),\quad \eta=c_2(S^\vee),\quad \theta=c_2(Q).
\tag{17.1}
$$
Plücker 坐标把直线 $\bigwedge^2P$ 送入 $\bigwedge^2 V$，所以 $\det S$ 是 Plücker 嵌入拉回的 $\mathcal O(-1)$。由 $c_1(S^\vee)=c_1(\det S^\vee)$，$h$ 是其超平面类。

固定超平面 $H\subset V$，设 $\varphi\in V^\vee$ 非零且 $\ker\varphi=H$。$\varphi$ 限制到 $P$ 得到 $S^\vee$ 的截面，零概形记作 $A_H=\{P:P\subset H\}$。它是 $\mathrm{Gr}_k(2,H)\simeq\mathbf P(H^\vee)$：在三维空间里平面由其消去的一维对偶方向决定。取位于 $A_H$ 的任意基点 $P_0$，选补空间的一条基向量在 $H$ 内、另一条在 $H$ 外。附近子空间是 $P_0$ 到补空间的线性映射的图，而 $\varphi|_P=0$ 恰消去图矩阵中指向 $H$ 外的一整行。两个独立坐标被消去，截面正则，故 $[A_H]=\eta$。

固定一维子空间 $L\subset V$，任取其生成元 $v\ne0$。$v$ 在 $Q$ 中的像给一个截面，零概形记作 $B_L=\{P:L\subset P\}$，同构于 $\mathbf P(V/L)$。在任一零点 $P_0$ 的图坐标中，$v$ 在商丛的分量是图映射作用于 $v$ 所得向量的相反数；以 $v$ 为第一基向量，两个分量正是图矩阵的第一列带负号。也是正则的两个方程，故 $[B_L]=\theta$。

## 17.2　乘法从四个局部坐标里读出来

由总 Chern 类公式 $c(S)c(Q)=1$，先在余维一比较，得 $c_1(Q)=-c_1(S)=h$。继续比较高次项可得
$$
(1-h+\eta)(1+h+\theta)=1,\qquad
\theta=h^2-\eta,\quad h^3-2h\eta=0,\quad
h^4-3h^2\eta+\eta^2=0.
\tag{17.2}
$$
第一因子来自对偶丛的 Chern 类偶次不变、奇次取负，可见 [Stacks Project，Chern 类与对偶](https://stacks.math.columbia.edu/tag/0FA5)。余维二的系数给出 $\theta=h^2-\eta$；余维三、四的系数分别是 $-h\theta+h\eta$、$\eta\theta$。将 $\theta$ 的表达式代回，就得到 (17.2) 的最后两条关系。

为独立检查两种平面的配对，取不同的三维空间 $H_1,H_2$，它们的交 $P_0=H_1\cap H_2$ 是唯一同时躺在二者中的二维子空间。于 $P_0$ 选择适应两个线性式的补空间基，将两个条件写成图矩阵的两行均为零。局部交环为 $k$，所以 $\eta^2$ 是一点的类。取不同的一维子空间 $L_1,L_2$，它们张成唯一同时包含二者的二维子空间，选这两个方向作基，两条件分别消去图矩阵的两列，故 $\theta^2$ 也是一点的类。若 $L\not\subset H$，则 $A_H\cap B_L$ 为空，故 $\eta\theta=0$。在这些计算里，可以为同一个类选择不同截面代表，因为第17.1节已经分别识别了每个选择的类。

在 $A_H$ 上，Plücker 嵌入正是 $\mathbf P(\bigwedge^2 H)$ 这个线性平面：三维空间中每个非零二向量都可分解，在三个 Plücker 图逐一展开即得。因此 $h\eta$ 是其中一条线的类，$h^2\eta$ 是其上一点的类；超平面在这个线性平面上的交均可取为约化线或点。由 (17.2) 又得
$$
h^2\eta=\eta^2=\theta^2,\qquad
\deg(h^4)=2,\qquad
\deg(\eta^2)=\deg(\theta^2)=1,\quad \deg(\eta\theta)=0.
\tag{17.3}
$$
其中前两个平方可不先比较任意点的类：$\eta\theta=0$ 与 $h^2=\eta+\theta$ 已给 $h^2\eta=\eta^2$，而由 (17.2) 有 $h^2\theta=h^4-h^2\eta=h^2\eta$，故也等于 $\theta^2$。

## 17.3　这就是全部关系

**定理 17.1（整数 Chow 环）。** 把形式变量 $H_0,U_0$ 分别赋予次数一、二，则
$$
\operatorname{CH}^\ast(X)\simeq
\mathbb Z[H_0,U_0]\big/(H_0^3-2H_0 U_0,\ H_0^4-3H_0^2 U_0+U_0^2),
\qquad H_0\mapsto h,\ U_0\mapsto\eta .
\tag{17.4}
$$
加法上，余维从零到四的秩依次是 $1,1,2,1,1$，没有挠元。

**证明。** 先证生成。由[第十五章](15_schubert_cells_and_an_intersection_cycle.md)的式 (15.1)，可取闭滤过

$$
\varnothing\subset\Sigma_{1,2}\subset\Sigma_{1,3}\subset\Sigma_{2,3}
\subset\Sigma_{2,3}\cup\Sigma_{1,4}\subset\Sigma_{2,4}\subset X.
$$

每一步开补恰是一个仿射胞腔。对每一步，用定理 10.6 的 Chow 局部化
$$
\operatorname{CH}_i(\text{旧闭集})\longrightarrow
\operatorname{CH}_i(\text{新闭集})\longrightarrow
\operatorname{CH}_i(\text{新胞腔})\longrightarrow0.
$$
由命题 10.8，$\mathrm{CH}_i(\mathbf A^r_k)$ 在 $i=r$ 时由整个胞腔的类生成，其他次数为零。若 $i=r$，用新胞腔在新闭集中的闭包提升这个生成元。任一新闭集上的类减去适当倍数的提升后落入限制的核，按 (10.6) 由旧闭集推入。若 $i\ne r$，所有类已由旧闭集推入。六个闭包从四维到零维，依次是 $X$、Schubert 超平面、两种平面、Schubert 线和一点。由 (17.1)–(17.3)，可以用 $1,h,\eta,\theta,h\eta,\eta^2$ 表示这些类。Schubert 线是 $A_{F_3}$ 中还包含 $F_1$ 的平面所成的一条线，最低胞腔的点可用该线上的一个超平面截面选出。于是 $h,\eta$ 生成。

在式 (17.4) 的候选商环中省略形式下标来算。用第四次关系减去第一条关系乘 $h$，得 $\eta^2=h^2\eta$；再乘 $h$ 并与 $h^3\eta=2h\eta^2$ 比较，得 $h\eta^2=0$。所以 $\eta^3=h^2\eta^2=0$。用 $h^3=2h\eta$ 降低 $h$ 的次数，再用以上关系，说明候选环由 $1,h,h^2,\eta,h\eta,\eta^2$ 作为整数模张成。最后，在 Chow 环中余维二的 $\eta,\theta$ 独立：一个整数线性组合若为零，分别乘 $\eta,\theta$ 再取次数，就由 (17.3) 读回两个系数。每个只需一个生成元的次数也没有非零整数关系，因为 $\eta^2$ 本身有次数一，$h\eta$ 可乘 $h$、$h$ 可乘 $h\eta$、$1$ 可乘 $\eta^2$，均给有次数一的类。故候选环所列六个生成元的像也独立，(17.4) 不再有别的关系。

于是连续四次取 Schubert 超平面的交叉次数确为二。[第十六章](16_four_skew_lines_and_eigenline_scheme.md) 的非标量计算把这个数落实成具体零概形；标量配置的交是一条曲线，此时环内积仍有次数二，却不是对所有可见公截线逐个数出来的。

## 习题

[查看本章题解](SOLUTIONS.md#第十七章)

<div data-mb-exercise="ch17-ex01">

**练习 17.1。** 在 $A_H=\mathbf P(H^\vee)$ 上限制 $Q$，在 $B_L=\mathbf P(V/L)$ 上限制 $S$。分别选一个固定的线性补空间写出这两个秩二丛的直和分解，解释它们如何再次给出 $\eta\theta=0$。

</div>

<div data-mb-exercise="ch17-ex02">

**练习 17.2。** 计算 $\deg((2h)^4)$ 和 $\deg(h^2(3\eta-2\theta))$。第一个结果如何解释为四个 Plücker 二次截面适当交叉时的总次数，为什么不能直接解释成某一退化图形里的不同点数？

</div>

<div data-mb-exercise="ch17-ex03">

**练习 17.3。** 求 $\deg((2\eta-3\theta)(\eta+4\theta))$。若仅知道一个类 $\xi$ 满足 $\deg(\xi\eta)=5$ 与 $\deg(\xi\theta)=-2$，在 $\xi\in\operatorname{CH}^2(X)$ 的假定下写出 $\xi$，并说明唯一性。

</div>

<div data-mb-exercise="ch17-ex04">

**练习 17.4。** 固定 $H$，让 $M$ 为不包含于 $H$ 的二维子空间。以概形论的方程求 $A_H\cap D_M$，并与 $M\subset H$ 的情形比较。为什么两种选择给出的集合维数不同，却只涉及同一个 Chow 环乘积 $h\eta$？

</div>

<div data-mb-exercise="ch17-ex05">

**练习 17.5。** 只从 (17.4) 的候选商环的两条关系计算 $H_0^3$、$H_0^4$、$H_0^5$ 与 $U_0^3$。再用它们把任意次数至多四的单项式化成六个生成元的整数组合，列出哪些余维四的单项式等于一点类、哪个等于两倍。

</div>

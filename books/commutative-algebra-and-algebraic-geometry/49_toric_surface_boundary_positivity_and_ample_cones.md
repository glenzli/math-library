# 第四十九章　环面曲面的边界正性与丰沛锥：局部交叉数怎样变成全局支撑条件

刚才已经用严格支撑函数刻画了光滑完备环面概形的丰沛线丛，但在具体二维扇上，逐个极大锥检查所有锥外射线的不等式仍可能繁琐。我们可以进一步把这个全局条件缩成一组局部数值：在每条边界射线两侧，相邻极大锥就对应多面体的一条边，其长度正好由相应除子与边界曲线的交叉数给出。若这些局部长度全部非负，支撑函数的每次折弯便是凹的，因而整个函数为凹；若全部严格为正，则每个锥都有自己的严格支撑顶点。由此可直接证明光滑完备环面曲面的 nef 与 ample 判据只需检查有限条不变边界曲线，并计算 Hirzebruch 曲面及吹起射影平面的丰沛锥。

## 49.1 跨一条射线的局部支撑差

取光滑完备二维扇，射线原始向量逆时针排列为 $v_1,\ldots,v_r$。依[曲面交叉数公式](47_toric_surface_intersections_and_blowup_chern_numbers.md)，存在整数 $b_i$ 使
$$
 v_{i-1}+v_{i+1}=b_i v_i,\qquad D_i^2=-b_i.
$$
为避免与除子系数混淆，这里称邻射线关系系数为 $b_i$。令 $D=\sum_j a_jD_j$ 为不变 Cartier 除子，$\sigma_i=\langle v_i,v_{i+1}\rangle$，记该极大锥的局部字符为 $m_i$，即
$\langle m_i,v_i\rangle=-a_i,\ \langle m_i,v_{i+1}\rangle=-a_{i+1}$。
由于 $m_i,m_{i-1}$ 在共享射线 $v_i$ 上取值相等，其差属于垂直于 $v_i$ 的秩一整格。令 $\epsilon_i\in M$ 是满足
$$
 \langle\epsilon_i,v_i\rangle=0,\qquad
 \langle\epsilon_i,v_{i+1}\rangle=-1
$$
的原始格向量（因相邻射线组成整数基，可确定这样的唯一向量）。由邻射线关系计算
$$
 \begin{aligned}
 \langle m_i-m_{i-1},v_{i+1}\rangle
 &= -a_{i+1}-
    \langle m_{i-1},b_i v_i-v_{i-1}\rangle\\
 &=b_i a_i-a_{i-1}-a_{i+1}.
 \end{aligned}
$$
而由自交与邻接交叉数，
$$
 D\cdot D_i=a_{i-1}-b_i a_i+a_{i+1}.
$$
因此得到精确公式
$$
 \boxed{m_i-m_{i-1}=(D\cdot D_i)\,\epsilon_i.}
$$
这里边界交叉数为普通整数；在支撑函数确为凹且长度正时，它就是多面体上对应两顶点之间边的格长度，而不只是任意实欧氏长度。

## 49.2 凹支撑的全局条件来自局部折弯

令 $\varphi(v)=\langle m_i,v\rangle$ 对 $v\in\sigma_i$，这些函数在共享射线上相同。若 $D\cdot D_i\ge0$，上一节公式表明在 $v_i$ 右侧局部锥 $\sigma_i$ 中（按逆时针跨入该锥），
$$
 \langle m_i,v\rangle-\langle m_{i-1},v\rangle
  =(D\cdot D_i)\langle\epsilon_i,v\rangle\le0,
$$
因为 $\epsilon_i$ 在共享射线取零，在另一射线 $v_{i+1}$ 取负值。另一方面 $\langle\epsilon_i,v_{i-1}\rangle=1$，故在另一侧 $\sigma_{i-1}$ 中符号相反。这恰说明靠近共享射线的局部支撑函数等于两边线性函数的最小值。

**引理。** 若全部 $D\cdot D_i\ge0$，则 $\varphi$ 在 $N_\mathbb R$ 上为凹函数，进而每个 $m_i$ 都满足 $P_D$ 的全部不等式。若全部交数严格正，则支撑在每个极大锥之外的射线不等式严格成立。

**证明。** 考察任意一条线段，先假定它避开原点并横向穿过射线而不是沿着射线走。在线段两端之间，$\varphi$ 只在有限个跨射线位置改变线性表达式。由前面的局部最小值表示，当线段从一个锥跨到邻锥时其一元斜率只可能下降或不变：设跨越点的参数为 $t_0$，两侧线性表达差为 $c(t-t_0)$，在跨入侧其自身不大于旧表达，故跨入侧斜率不超过离开侧。反向跨越同理。故沿整条线段函数斜率非增，线段限制为凹函数。对经过原点、接触射线的其他线段，可选择趋近的横向一般线段（避开有限个指定方向及通过原点的情形），由 $\varphi$ 的连续性将凹不等式取极限。因此 $\varphi$ 全局为凹。

对任一极大锥 $\sigma_i$，取其内部一点 $v_0$，则附近支撑函数为线性函数 $m_i$。沿从 $v_0$ 到任意点 $v$ 的线段，凹性意味着从起点的初始线性延伸给上界，
$$
 \varphi(v)\le\varphi(v_0)+\langle m_i,v-v_0\rangle=\langle m_i,v\rangle.
$$
特别在每条射线取 $v=v_\rho$，左边为 $-a_\rho$，所以 $m_i\in P_D$。若所有 $D\cdot D_j>0$，每次确实横向跨越一条射线都会使斜率严格下降。对 $v\notin\sigma_i$，可以在 $\sigma_i$ 内部选取 $v_0$ 使线段避开原点并且第一次退出 $\sigma_i$ 时横向穿过其边界射线；因终点在锥外且锥闭，这次退出一定发生于线段严格内部。第一次跨越产生严格斜率下降，之后不可能上升，所以终点不等式严格。对于终点恰在另一条射线上，也不影响之前这次严格下降。故所有锥外射线上都得严格支撑，证毕。

反方向若 $m_{i-1}\in P_D$，它一定在 $v_{i+1}$ 上满足 $\langle m_{i-1},v_{i+1}\rangle\ge -a_{i+1}$。由第四十九章第一节计算，左行差 $\langle m_i-m_{i-1},v_{i+1}\rangle=-D\cdot D_i$ 非正，故 $D\cdot D_i\ge0$。若条件严格，则 $v_{i+1}$ 不属于 $\sigma_{i-1}$，不等式为严格，给 $D\cdot D_i>0$。

## 49.3 nef 与 ample 的边界交数判据

对于完备光滑曲面，称 Cartier 除子 $D$ 为 nef（数值有效），若它与每条积分曲线的交数非负。全局生成线丛一定 nef，因为在任一曲线上可以取一个不在该曲线上恒为零的全局截面，其限制给该线丛的非零截面，零点除子次数非负。ample 线丛则与每条完备积分曲线交数严格正。

**定理（光滑完备环面曲面的边界正性）。**
$$
 \begin{aligned}
 D \text{ nef}
 &\quad\Longleftrightarrow\quad D\cdot D_i\ge0\ \text{对每条边界曲线}
 \quad\Longleftrightarrow\quad \mathcal O(D)\text{ 全局生成},\\
 D \text{ ample}
 &\quad\Longleftrightarrow\quad D\cdot D_i>0\ \text{对每条边界曲线}.
 \end{aligned}
$$
而第二个条件还等价于 $\mathcal O(D)$ very ample。

**证明。** nef 必给边界曲线的非负交数；若所有这些交数非负，由上一节引理，各局部字符均在 $P_D$ 内，按[截面多面体全局生成判据](41_toric_section_polytopes_and_lattice_point_bases.md)得线丛全局生成，再由前述性质得 nef。这证明第一组等价。

ample 必给每条边界曲线正交数。反向若这些交数全正，由上节严格支撑引理得到第四十八章的严格条件，进而[单项式射影嵌入定理](48_toric_strict_support_and_monomial_projective_embeddings.md)给 very ample，从而 ample。完成证明。这里虽然 nef 原本条件要对全部积分曲线检查，结论真正将其缩减为有限条边界曲线；证明依赖扇的局部凹性与全局截面构造，不能对任意完备曲面照搬这种有限检验。

## 49.4 两类熟悉曲面的锥

先考虑 Hirzebruch 曲面 $F_h$（$h\ge0$）的扇
$$
 (1,0),(0,1),(-1,h),(0,-1).
$$
记自交为负的第二条射线除子类为 $S$（当 $h=0$ 时自交为零），第一射线除子类为 $F$。由除子类群精确序列，两份主除子关系为 $D_1-D_3=0$、$D_2+hD_3-D_4=0$，故 $[D_3]=F,[D_4]=S+hF$，且 $S,F$ 是自由基。从交叉矩阵知道
$$
 S^2=-h,\quad S\cdot F=1,\quad F^2=0.
$$
对 $D=aS+bF$，边界交数分别为
$$
 D\cdot F=a,\qquad D\cdot S=b-ah,\qquad
 D\cdot(S+hF)=b,
$$
另一条纤维曲线交数也为 $a$。因此 $a,b$ 为整数时
$$
 D\text{ nef}\Longleftrightarrow a\ge0,\ b\ge ah,\qquad
 D\text{ ample}\Longleftrightarrow a>0,\ b>ah.
$$
当 $h\ge0$，这些不等式已自动包含 $b$ 非负或严格正的要求。由典范类公式得到 $-K=2S+(h+2)F$，故反典范除子 ample 当且仅当 $h<2$，nef 当且仅当 $h\le2$。这补全前面仅凭负交叉数得到的排除条件。

再看在一个环面固定点吹起 $\mathbb P^2$ 的扇。记 $H$ 为不经过吹起点的超平面类拉回，$E$ 为例外曲线。边界类如第四十四章所算是 $H-E,E,H-E,H$。利用上两章交叉公式可得 $H^2=1,E^2=-1,H\cdot E=0$。对 $D=aH-bE$，相应不同类型的边界交数为
$$
 D\cdot E=b,\qquad D\cdot(H-E)=a-b,\qquad D\cdot H=a.
$$
因此
$$
 D\text{ nef}\Longleftrightarrow a\ge b\ge0,\qquad
 D\text{ ample}\Longleftrightarrow a>b>0.
$$
这给出完整的整数丰沛区域。它也与直接看截面多面体的切角一致：要有真正的严格支撑，既不能使例外曲线方向的切边长度为零，也不能使原来的相关边被切到长度为零。

## 习题

<div data-mb-exercise="ch49-ex01">

在 $\mathbb P^2$ 扇上，三个边界除子自交均为一、两两交叉一次。若 $D=\sum_i a_iD_i$，求其与各边界曲线的交数，并用本章判据说明何时 nef 或 ample。

</div>

<div data-mb-exercise="ch49-ex02">

对 $F_3$，取 $D=2S+7F$ 与 $D'=2S+6F$，计算它们与所有类型的边界曲线的交数。判断每个是否 nef、ample、全局生成。

</div>

<div data-mb-exercise="ch49-ex03">

设 $D=aH-bE$ 是吹起 $\mathbb P^2$ 一点后的 Cartier 除子。取参数 $(a,b)=(4,1),(3,3),(2,-1)$，分别判断 nef、ample 状态，并指出制约条件来自哪条边界曲线。

</div>

<div data-mb-exercise="ch49-ex04">

在 $\mathbb P^2$ 的射线 $(1,0),(0,1),(-1,-1)$ 上取除子系数 $(0,0,d)$，求第一与第二个相邻极大锥的局部字符差，对共享射线 $(0,1)$ 求 $\epsilon_i$，验证差系数恰为相应边界交数。

</div>

<div data-mb-exercise="ch49-ex05">

对 $F_h$ 的反典范除子 $-K=2S+(h+2)F$，在 $h=0,1,2,3$ 时列出是否 nef、是否 ample，并解释当 $h\ge2$ 时为什么即使某些边界交数仍严格正，也无法得到 ample。

</div>

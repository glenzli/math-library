# 第八章　带根森林与拉普拉斯预解核

上一章固定根集后数森林，每个分量只能有一个指定根。现在让每个顶点都能成为根，只是给不同的根不同权重。随机取一片这样的森林时，从顶点 $x$ 看，它所在那棵树的根是 $y$ 的概率是多少？答案不是只看 $x,y$ 是否相邻，而是一个矩阵逆的第 $(x,y)$ 项。根权都相同时，同一个矩阵还描述了在一个随机时刻读取图的温度。

## 8.1　给根赋权，再加一个顶点

沿用[第七章](07_matrix_tree_and_resistance_forest_ratios.md)的有限非空无向简单图 $G=(V,E,w)$，不要求连通。给每个顶点 $x$ 赋根权 $q_x>0$，以 $Q=\operatorname{diag}(q_x)$ 记对角矩阵，并写 $M=L+Q$。由于
$$
f^{\mathsf T}Mf=f^{\mathsf T}Lf+\sum_x q_x f(x)^2>0
\quad\text{对 }f\ne0,
$$
$M$ 可逆。

**定义 8.1（带根森林的权与概率）。** 带根生成森林由生成森林 $F$ 的边集和一个根集 $B$ 组成，要求每个分量恰有一个 $B$ 中的顶点。其权记为
$$
\omega(F,B)=\prod_{e\in F}w_e\prod_{b\in B}q_b.
$$
所有方案的权和记为 $Z(G;q)$。因为无边且每点为根也是一个正权方案，$Z(G;q)>0$。按 $\omega(F,B)/Z(G;q)$ 选森林，记 $\rho(x)$ 为 $x$ 所在分量的根；此符号随所选森林变化，而 $q_x$ 只是确定的参数。

**命题 8.2（所有根集的权和）。** 有
$$
Z(G;q)=\det M.
$$

**证明。** 增设一个顶点 $\star$，从它到每个 $x\in V$ 添一条权为 $q_x$ 的边，得连通图 $G^\star$。对 $G^\star$ 的一棵生成树删去 $\star$ 和相接边，每个剩余分量至少有一个顶点原先连到 $\star$，否则该分量在原树就不连通。至多也只有一个，否则分量内到两个连接点的路与两条新边组成圈。因此在每个剩余分量中，把唯一连到 $\star$ 的顶点记为根。

反过来，给带根森林的每个根接一条连到 $\star$ 的新边，得到连通的生成子图。它没有圈：原分量内无圈，而经过 $\star$ 的圈会要求同一旧分量连到 $\star$ 至少两次。两个构造互逆，且新树权恰为 $\omega(F,B)$。$G^\star$ 的拉普拉斯删去 $\star$ 对应的行列后是 $L+Q$，因为新边只给 $x$ 的原对角元增加 $q_x$。由推论 7.4，$\det M$ 即 $G^\star$ 的生成树权和，也就是所求。

## 8.2　一个逆矩阵项为何给出根概率

仅知道总权还不知道根会落在哪。继续使用增设点 $\star$，这次从 $G^\star$ 中数两分量生成森林。重要的是找出那些让 $x,y$ 在同一分量、而 $\star$ 在另一分量的边集。

**引理 8.3（接地逆矩阵的极化）。** 在 $G^\star$ 上用 $R^\star$ 记有效电阻，并约定 $R^\star(x,x)=0$。对任意 $x,y\in V$，
$$
(M^{-1})_{xy}
=\tfrac12\bigl(R^\star(x,\star)+R^\star(y,\star)-R^\star(x,y)\bigr).
$$

**证明。** 将 $\star$ 的电位设为零。对注入向量 $\mathbf e_x-\mathbf e_y$（只在 $V$ 上写坐标），解 $Mv=\mathbf e_x-\mathbf e_y$。补上 $\star$ 的零电位后，$\star$ 的净流出为零，因为全图净流出的和为零，且 $V$ 上给出的净流出已加到零。于是 $v(x)-v(y)=R^\star(x,y)$，理由与定理 7.5 的单位电流论证相同，且与选择哪一个零电位点无关。若 $x=y$，两边都是零。对注入向量 $\mathbf e_x$，由于补回 $\star$ 后在那里净流出 $-1$，相同论证给出
$$
R^\star(x,\star)=\mathbf e_x^{\mathsf T}M^{-1}\mathbf e_x,\qquad
R^\star(x,y)=(\mathbf e_x-\mathbf e_y)^{\mathsf T}M^{-1}(\mathbf e_x-\mathbf e_y).
$$
利用 $M^{-1}$ 的对称性展开第二式，即得第一条等式。

**定理 8.4（带根森林的预解核公式）。** 对任意顶点 $x,y\in V$，
$$
\mathbb P\bigl(\rho(x)=y\bigr)=q_y(M^{-1})_{xy}.
$$
因此矩阵 $K=M^{-1}Q$ 的所有条目非负，每一行之和为 $1$。行指标是要查询的顶点，列指标是它的根。

**证明。** 令 $\mathcal H$ 为 $G^\star$ 上所有恰有两个分量的生成森林，$H$ 的原边权与新边权的乘积记为 $w^\star(H)$。对不同顶点 $u,v$，由定理 7.5，
$$
Z(G;q)\,R^\star(u,v)
=\sum_{H\in\mathcal H}w^\star(H)\,\mathbf 1_{\{u\not\sim_H v\}},
$$
其中 $u\not\sim_H v$ 表示二者在 $H$ 中不连通。这等式对 $u=v$ 也成立，两边都为零。将它代入引理 8.3。对任一二分量森林 $H$，有
$$
\tfrac12\bigl(\mathbf 1_{\{x\not\sim_H\star\}}
+\mathbf 1_{\{y\not\sim_H\star\}}
-\mathbf 1_{\{x\not\sim_H y\}}\bigr)
=\mathbf 1_{\{x,y\text{ 都不在 }\star\text{ 的分量}\}}.
$$
若 $x,y$ 都在 $\star$ 那边，三项均为零；若恰有一个在另一边，得 $1-1$；若两个都在另一边，则它们相连，得 $2-0$。所以 $\det M\,(M^{-1})_{xy}$ 是 $x,y$ 同在不含 $\star$ 的分量的二分量森林的权和。

给每个这样的森林 $H$ 添边 $\{\star,y\}$，得到一棵生成树。按命题 8.2 删 $\star$ 后，原先含 $x,y$ 的分量现在以 $y$ 为根。反向操作是在对应的生成树中删掉 $\{\star,y\}$，它恰好把含 $x,y$ 的那棵树从 $\star$ 一侧分离出来。两法互逆，添边使每项权重正好乘以 $q_y$，于是根为 $y$ 的事件总权为 $q_y\,Z(G;q)(M^{-1})_{xy}$。除以总权即得概率。每个 $x$ 在任何方案中只有一个根，故关于所有 $y$ 的概率和为 $1$。

**例题 8.5（两个点的根权各不相同）。** $V=\{a,b\}$，边权为 $w>0$，根权为 $q_a=s,q_b=t$。无边方案权为 $st$；留边并根在 $a$ 或 $b$ 的方案权分别为 $ws,wt$。因此 $\mathbb P(\rho(a)=b)=wt/(st+ws+wt)$，而 $\mathbb P(\rho(b)=a)=ws/(st+ws+wt)$。由
$$
M^{-1}=\frac{1}{st+ws+wt}
\begin{pmatrix}w+t&w\\ w&w+s\end{pmatrix}
$$
可以看到，逆矩阵虽然对称，乘 $Q$ 后的概率核却不一定对称。两种根权相等时，才在此例中得到对称的 $K$。

## 8.3　均匀的根权与随机读取时间

**命题 8.6（图热半群的指数时间平均）。** 令每顶点热容量为 $1$，于是[第六章](06_graph_heat_maximum_principle.md)的全图热半群为 $P_t=e^{-tL}$。若所有根权相同、等于 $\alpha>0$，由定理 8.4 得到的核满足
$$
K_\alpha=\alpha(L+\alpha I)^{-1}
=\int_0^\infty \alpha e^{-\alpha t}P_t\,dt .
$$
因此，若在服从参数 $\alpha$ 的指数分布的一个随机时刻读温度，温度的期望是 $K_\alpha f$。在 $\alpha\to\infty$ 时 $K_\alpha$ 趋于恒等；在 $\alpha\downarrow0$ 时它趋于取每个连通分量内平均值的投影。

**证明。** $L$ 为实对称半正定矩阵。取正交特征基，在特征值 $\lambda\ge0$ 的方向上，$K_\alpha$ 的乘数为 $\alpha/(\alpha+\lambda)$，而右侧的积分为 $\int_0^\infty\alpha e^{-(\alpha+\lambda)t}dt=\alpha/(\alpha+\lambda)$。积分逐方向绝对收敛，故作为有限维矩阵积分存在。指数密度是 $\alpha e^{-\alpha t}$，由积分公式得到期望。$\alpha\to\infty$ 时每个方向的乘数趋于 $1$；$\alpha\downarrow0$ 时正特征值方向乘数趋于 $0$，零特征值方向乘数恒为 $1$。核空间正是各连通分量上分别常值的函数，因为 $f^{\mathsf T}Lf=0$ 当且仅当每条边上的温差为零。投影到这个空间时，一个分量的常值恰取该分量的算术平均。

森林根核并不是在固定时间的热核：同一个 $\alpha$ 把一系列热演化时间加权平均。若图中有互不连通的分量，端点的根不会跨到另一个分量，极限也不会混合它们各自保存的热量。

## 习题

[查看本章题解](SOLUTIONS.md#第八章)

<div data-mb-exercise="ch08-ex01">

**练习 8.1。** 三点路径 $a-b-c$ 的边权依次为 $u,v>0$，根权为 $q_a=s,q_b=t,q_c=r>0$。按保留零条、保留一条、保留两条边分组，求总权 $Z(G;q)$，再由森林直接数出 $\mathbb P(\rho(a)=c)$，并用逆矩阵的余子式核对。

</div>

<div data-mb-exercise="ch08-ex02">

**练习 8.2。** 若 $G$ 有两个互不相连的连通分量，证明在定义 8.1 的分布下，两分量的带根森林选择彼此独立。再取一个分量为单独一点 $a$、另一个分量为一条权 $2$ 的边 $bc$，且各根权均为 $1$，算出 $\rho(b)$ 的分布和整幅图的平均根数。

</div>

<div data-mb-exercise="ch08-ex03">

**练习 8.3。** 设三点路径的边权和热容量均取 $1$。写出三个 $L$ 的特征向量及特征值，用它们计算 $(K_\alpha)_{ac}$，其中 $a,c$ 是两个端点。代入 $\alpha=1$ 并与枚举森林得到的 $\mathbb P(\rho(a)=c)$ 核对。

</div>

<div data-mb-exercise="ch08-ex04">

**练习 8.4。** 对正根权 $q$，将 $K=(L+Q)^{-1}Q$ 看作状态集为 $V$ 的转移矩阵。证明它满足以 $\pi_x=q_x/\sum_z q_z$ 为分布的细致平衡。再从矩阵方程出发，找出所有平稳概率分布，区分连通与不连通情形。

</div>

<div data-mb-exercise="ch08-ex05">

**练习 8.5。** 所有根权取 $\alpha>0$，用 $N$ 记随机森林的根数，令 $\lambda_1,\ldots,\lambda_{|V|}$ 为 $L$ 的特征值，含重数。证明
$$
\mathbb E_\alpha N=\sum_i\frac{\alpha}{\lambda_i+\alpha},
\qquad
\operatorname{Var}_\alpha(N)=\sum_i\frac{\alpha\lambda_i}{(\lambda_i+\alpha)^2}.
$$
求两种极限 $\alpha\downarrow0$ 和 $\alpha\to\infty$ 下的平均根数，并说明何时方差为零。

</div>

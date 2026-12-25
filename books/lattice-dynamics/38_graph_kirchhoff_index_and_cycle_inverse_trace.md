# 第三十八章　周期格点取消常数方向以后，Laplace 逆的迹怎样计算全部点对的电阻距离

前面各章曾用图 Laplace 算子的行列式和质量正则化谱计算周期格点上的生成树与有根森林。本章回到同一个有限图的非零谱，改为研究其倒数之和。由于常数向量处在 Laplace 的核中，必须先取正交补上的逆。这个逆的迹与所有点对的有效电阻距离精确相连；而加权边电阻之和还具有与具体图形无关的 Foster 恒等式。我们将用有限周期环计算一个完整、可以手算验证的例子。

## 38.1　图 Laplace 的零模与正交补逆

设 $G=(V,E)$ 为有限连通无向图，$n=|V|\ge2$。每条无向边 $e=\{x,y\}$ 具有正权 $c_e$，任选定向并令 $b_e=e_x-e_y\in\mathbb R^n$（$e_x$ 表示点 $x$ 的单位坐标向量）。定义组合 Laplace 矩阵
$$
 L=\sum_{e\in E}c_e b_e b_e^\mathsf T.
 \tag{38.1}
$$
它实对称半正定，$L\mathbf1=0$。由
$$
 v^\mathsf T Lv=\sum_e c_e(v_x-v_y)^2
$$
可知若二次型为零，每条边上分量相等；连通性推出所有分量相等，因此核恰为 $\operatorname{span}(\mathbf1)$。记
$$
 P_0=\frac1n\mathbf1\mathbf1^\mathsf T,\qquad
 L^\dagger=\sum_{j=2}^n\lambda_j^{-1}u_j u_j^\mathsf T ,
 \tag{38.2}
$$
其中 $0=\lambda_1<\lambda_2\le\cdots\le\lambda_n$ 为排序谱、$u_j$ 为单位正交特征向量，$u_1=\mathbf1/\sqrt n$。这个 $L^\dagger$ 是常数正交补上的逆并在常数方向为零。由谱分解立即得到
$$
 LL^\dagger=L^\dagger L=I-P_0,\quad L^\dagger\mathbf1=0,
 \quad \operatorname{tr}L^\dagger=\sum_{j=2}^n\lambda_j^{-1}.
$$

对于两个节点 $x,y$，定义有效电阻距离为
$$
 R(x,y)=(e_x-e_y)^\mathsf T L^\dagger(e_x-e_y).
 \tag{38.3}
$$
它等于求解均值为零的单位源汇方程 $Lv=e_x-e_y$ 后的电压差 $v_x-v_y$；取 $x=y$ 时按定义为零。这个形式在换边定向时不变，因为每个 $b_e b_e^\mathsf T$ 不变。

## 38.2　Kirchhoff 指数的谱迹公式

**定理 38.1（点对电阻求和）。** 定义 Kirchhoff 指数（无序点对）
$$
 \operatorname{Kf}(G)=\sum_{\{x,y\}\subset V,\ x\ne y} R(x,y).
$$
则
$$
 \operatorname{Kf}(G)=n\operatorname{tr}L^\dagger
                 =n\sum_{j=2}^n\frac1{\lambda_j}.
 \tag{38.4}
$$
若 $X,Y$ 是独立均匀随机节点（允许相同），则
$$
 \mathbb E R(X,Y)=\frac2n\operatorname{tr}L^\dagger .
 \tag{38.5}
$$

**证明。** 对所有无序不同点对，有矩阵恒等式
$$
 \sum_{\{x,y\}}(e_x-e_y)(e_x-e_y)^\mathsf T
      =nI-\mathbf1\mathbf1^\mathsf T.
$$
确实对角每个位置被 $n-1$ 对包含，所以为 $n-1$；非对角每个位置恰在那个点对中给 $-1$。将 (38.3) 写为迹内积，对上述恒等式乘 $L^\dagger$ 并取迹。利用 $L^\dagger\mathbf1=0$，得 $\operatorname{Kf}=n\operatorname{tr}L^\dagger$，再代入谱表达式即得 (38.4)。对均匀独立点对，所有有序点对权重为 $1/n^2$，相同点贡献零，而不同点对各计算两次，故 $\mathbb ER=2\operatorname{Kf}/n^2$，得到 (38.5)。证毕。

若固定要求 $X\ne Y$ 且在有序不同点对中均匀选取，平均值则是 $2\operatorname{Kf}/[n(n-1)]$。两种归一不同，后续将明确采用 (38.5) 的含相同点平均值。

## 38.3　Foster 恒等式：只加权求和所有边

**定理 38.2（Foster）。** 对每条边以其权重 $c_e$ 乘端点电阻，有
$$
 \sum_{e=\{x,y\}\in E} c_e R(x,y)=n-1 .
 \tag{38.6}
$$

**证明。** 用 (38.3) 和 (38.1) 化为
$$
 \sum_e c_e b_e^\mathsf T L^\dagger b_e
    =\operatorname{tr}\left(L^\dagger\sum_e c_e b_e b_e^\mathsf T\right)
    =\operatorname{tr}(L^\dagger L)
    =\operatorname{tr}(I-P_0)=n-1 .
$$
每个无向边出现一次，因此不含额外的二倍计数因子。证毕。

这一恒等式与全部点对的 Kirchhoff 指数不同：它只求和图中实际有边的两端，并以边权重相乘。若图中所有边权相同为一，并且图的自同构群在所有边上可传递，则每条边的端点电阻相同；由 (38.6) 得
$$
 R_{\rm edge}=(n-1)/|E|.
 \tag{38.7}
$$
这是纯局部边量的精确平均恒等式；即便远距离点对电阻在大型图中增长，单边电阻也可能趋于有限常数。

## 38.4　周期环图的精确计算

令 $G=C_N$ 为 $N\ge3$ 个节点的周期环，每边权为一。顶点可记为 $\mathbb Z/N\mathbb Z$；从点 $0$ 到点 $k$（$1\le k\le N-1$）沿两个方向的路径长度分别为 $k$、$N-k$。

**定理 38.3（周期环的电阻及倒谱和）。** 对 $C_N$，有
$$
 R(0,k)=\frac{k(N-k)}N,\qquad
 \operatorname{Kf}(C_N)=\frac{N(N^2-1)}{12}.
 \tag{38.8}
$$
特别地
$$
 \operatorname{tr}L^\dagger=\frac{N^2-1}{12},\qquad
 \sum_{k=1}^{N-1}\frac1{4\sin^2(\pi k/N)}
         =\frac{N^2-1}{12}.
 \tag{38.9}
$$

**证明。** 对单位源汇 $e_0-e_k$ 求势差。除两端外的每个环节点只连两个相邻点，Laplace 方程在内部为零，故每条弧上的势值沿弧线性变化。若端点势差为 $V_0$，沿长度为 $k$ 的弧的恒定边差为 $V_0/k$，沿长度为 $N-k$ 的弧则为 $V_0/(N-k)$。在源点，方程给两向边差之和为一，
$$
 V_0(1/k+1/(N-k))=1.
$$
于是 $V_0=k(N-k)/N$，即所求 (38.3)。

对每个起点，每个距离参数 $k=1,\ldots,N-1$ 恰对应一个终点，所以无序点对和为
$$
 \operatorname{Kf}(C_N)
   =\frac N2\sum_{k=1}^{N-1}\frac{k(N-k)}N
   =\frac12\left(N\frac{N(N-1)}2
                  -\frac{N(N-1)(2N-1)}6\right)
   =\frac{N(N^2-1)}{12}.
$$
再用 (38.4) 得逆迹。另一方面，周期环 Fourier 特征向量 $x\mapsto N^{-1/2}e^{2\pi\mathrm i k x/N}$ 的 Laplace 特征值为 $2-2\cos(2\pi k/N)=4\sin^2(\pi k/N)$。该复正交 Fourier 基与实谱的特征值重数一致。取全部非零谱倒数求和便得三角恒等式。证毕。

归一化迹
$$
 \frac1N\operatorname{tr}L^\dagger=\frac{N^2-1}{12N}
$$
随周期环长度线性增长。而取相邻点 $k=1$ 时 $R(0,1)=(N-1)/N\to1$，与 (38.7)（边数 $N$）一致。这一鲜明区别正来自全点对与局部边两种求和的不同归一。

## 38.5　正质量迹如何趋向零质量的逆

仍对任意有限连通图，设 $K_\mu=(L+\mu I)^{-1}$，$\mu>0$。需先消去常数零模：
$$
 K_\mu-\mu^{-1}P_0
     =\sum_{j=2}^n(\lambda_j+\mu)^{-1}u_j u_j^\mathsf T .
$$

**推论 38.4（消零模后的迹误差）。** 有
$$
 0\le \operatorname{tr}L^\dagger
             -\left(\operatorname{tr}K_\mu-\frac1\mu\right)
 =\sum_{j=2}^n\frac{\mu}{\lambda_j(\lambda_j+\mu)}
 \le\mu\sum_{j=2}^n\frac1{\lambda_j^2}.
 \tag{38.10}
$$
所以固定有限图上，消零模的正质量逆迹单调趋近零质量逆迹。

**证明。** 上面的谱展开给出消零模的迹为 $\sum_{j\ge2}(\lambda_j+\mu)^{-1}$。逐项从 $\lambda_j^{-1}$ 中减去 $(\lambda_j+\mu)^{-1}$，即给中间恒等式。分母 $\lambda_j(\lambda_j+\mu)\ge\lambda_j^2$ 且均为正，得到界。每一项随 $\mu\downarrow0$ 增至 $\lambda_j^{-1}$，有限和也如此。证毕。

若同时改变格点数 $N$，谱隙 $\lambda_2$ 可能趋零；(38.10) 中上界含全部谱平方倒数，因此不能把有限图的零质量极限不加证明地交换为无穷图或热力学极限。下一章将直接在零质量有限周期格上研究这个归一化逆迹随维数的增长和收敛。

## 习题

<div data-mb-exercise="ch38-ex01">

**38.1　两点图。** 两个节点之间仅一条权重 $c>0$ 的边。求 $L$ 非零特征值、电阻、Kirchhoff 指数及 (38.5) 的平均电阻，并核对 Foster 恒等式。

</div>

<div data-mb-exercise="ch38-ex02">

**38.2　六点环。** 求 $C_6$ 的 $R(0,1),R(0,2),R(0,3)$，以及 Kirchhoff 指数与归一化逆迹。

</div>

<div data-mb-exercise="ch38-ex03">

**38.3　三角函数恒等式核对。** 在 $N=4$ 的周期环上，直接求全部非零 Laplace 特征值，检验 (38.9)。

</div>

<div data-mb-exercise="ch38-ex04">

**38.4　完整图的电阻。** 无自环单位权完全图 $K_n$ 的 Laplace 为 $nI-\mathbf1\mathbf1^\mathsf T$。求所有不同点的电阻、Kirchhoff 指数与加权边电阻和。

</div>

<div data-mb-exercise="ch38-ex05">

**38.5　去零模的正质量修正。** 对 $C_3$，列出非零特征值。求 $\operatorname{tr}K_\mu-1/\mu$，并给与 $\operatorname{tr}L^\dagger$ 的差；检验 (38.10) 的上界。

</div>

[查看本章题解](SOLUTIONS.md#第三十八章)

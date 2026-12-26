# 第三十七章　把图上的多个状态合成一个状态时，什么时候仍得到精确的 Markov 链

前几章从不同图的基本矩阵、谱和击中时间提取整体时间尺度。对于一个顶点很多的有限图，常希望把若干状态组成一块，再研究块与块之间的扩散。这种分块平均表面上总可以构造一个较小的转移矩阵，但它什么时候真的描述原链观测到的块过程？本章用加权 Hilbert 空间中的条件平均投影表达这种粗化，证明精确合并（lumpability）的充要条件以及可逆谱的交错关系。下一章将讨论分块条件只有近似成立时的误差。

## 37.1　可逆有限链和分块 Hilbert 空间

设 $P=[P_{xy}]_{x,y\in V}$ 为有限不可约 Markov 转移矩阵，按行随机约定，$P$ 对实函数作用为 $(Pf)(x)=\sum_yP_{xy}f(y)$。假设存在严格正概率平稳分布 $\pi$，并满足细致平衡
$$
 \pi_xP_{xy}=\pi_yP_{yx}.
$$
因此 $P$ 在 $H=L^2(V,\pi)$（内积 $\langle f,g\rangle_\pi=\sum_x\pi_xf(x)g(x)$）上自伴，且为范数不超过一的线性算子：由 Jensen 不等式，
$$
 \|Pf\|_\pi^2\le \sum_x\pi_x\sum_yP_{xy}f(y)^2
                        =\sum_y\pi_y f(y)^2.
$$
取非平凡分块 $V=V_1\sqcup\cdots\sqcup V_m$，各块非空，以下取 $2\le m\le |V|$。令 $\bar\pi_a=\sum_{x\in V_a}\pi_x>0$，粗空间为 $\overline H=L^2(\{1,\ldots,m\},\bar\pi)$。

定义从粗函数提升到原图的算子 $J:\overline H\to H$ 及条件平均 $E:H\to\overline H$：
$$
 (Jg)(x)=g(a)\quad(x\in V_a),\qquad
 (Ef)(a)=\frac1{\bar\pi_a}\sum_{x\in V_a}\pi_x f(x).
 \tag{37.1}
$$
直接代入内积给
$$
 \|Jg\|_\pi=\|g\|_{\bar\pi},\qquad E=J^*,\qquad EJ=I.
$$
故 $\Pi=JE$ 是块常值函数子空间 $H_c=\operatorname{ran}J$ 的正交投影。其正交补
$$
 H_f=\ker E
$$
由每个块内部加权平均为零的函数组成。任意 $f$ 都有唯一正交分解 $f=JEf+(I-\Pi)f$，将原链上的函数分成块平均与块内剩余两部分。

## 37.2　始终可以构造的粗链

定义压缩算子
$$
 \bar P=EPJ:\overline H\to\overline H.
 \tag{37.2}
$$
对于 $x\in V_a$，记 $p_x(b)=\sum_{y\in V_b}P_{xy}$。则
$$
 \bar P_{ab}=\frac1{\bar\pi_a}\sum_{x\in V_a}
                              \pi_x p_x(b).
 \tag{37.3}
$$
每个元素非负，行和为一；粗分布满足细致平衡，因为
$$
 \bar\pi_a\bar P_{ab}
 =\sum_{x\in V_a,y\in V_b}\pi_xP_{xy}
 =\sum_{x\in V_a,y\in V_b}\pi_yP_{yx}
 =\bar\pi_b\bar P_{ba}.
$$
所以 $\bar P$ 是以 $\bar\pi$ 为平稳分布的可逆转移矩阵。它也不可约：对任意两个粗块，选原链中相应节点及连接它们的正概率路径；记录沿途块编号，每次跨块的正转移都使 (37.3) 对应元素严格正，故得到一条从起始粗块到目标粗块的正概率路径（相邻重复的块可删除）。因此粗链所有状态互通。

不过，即使 $\bar P$ 是完全合法的 Markov 转移矩阵，也不能据此断言把原链每一步仅记录块编号就得到这个粗链。公式 (37.3) 是在各块内按平稳比例取平均；实际条件分布可能因过去历史而不是此比例。

## 37.3　精确合并的充要条件

称分块满足精确合并（strong lumpability），若对原链的任意初始分布，把每个状态只记录所属块编号，所得过程为具有同一个转移矩阵的齐次 Markov 链。这里“同一个”包含不同初始分布必须得到相同的块间转移，而不是对每一个初始分布另选一个矩阵。

**定理 37.1（精确合并等价）。** 以下条件等价：

1. 分块精确合并，并且所得统一转移矩阵正是 $\bar P$。
2. 对每个 $a,b$，总转移概率 $p_x(b)$ 对 $x\in V_a$ 不依赖具体 $x$。
3. $P$ 保持粗子空间 $H_c$ 不变，等价于
$$
 PJ=J\bar P .
 \tag{37.4}
$$
4. $P$ 与正交投影交换，即 $P\Pi=\Pi P$。

**证明。** 若条件1成立，在任意固定 $x\in V_a$ 处取确定性初值，块观测的一步转移概率恰为 $p_x(b)$，故它必须等于统一矩阵的 $ab$ 元素，得到2。若2成立，条件于块过程到时刻 $k$ 为止的全部历史，且当前块为 $a$，则真实当前状态虽可能在 $V_a$ 内任意分布，但每个可能状态对下一块 $b$ 的转移概率均相同。对这些可能状态求条件平均即仍为这一共同值，所以块过程满足齐次 Markov 性且转移概率恰为 (37.3)，得1。

条件2等价于对任意粗函数 $g$，$(PJg)(x)=\sum_bp_x(b)g(b)$ 对每个块内的 $x$ 恒定，正是保持 $H_c$。若保持 $H_c$，则 $PJg=\Pi PJg=JEPJg=J\bar Pg$，得 (37.4)；反向显然。

若粗子空间不变，因为 $P$ 自伴，其正交补 $H_f$ 也不变：对 $h\in H_f,g\in H_c$，$\langle Ph,g\rangle_\pi=\langle h,Pg\rangle_\pi=0$。于是正交分解两部分都不变，$P$ 与 $\Pi$ 交换。反向若交换，则对 $g\in H_c$，$Pg=P\Pi g=\Pi Pg\in H_c$。证毕。

由 (37.4) 归纳得整条时间演化 $P^kJ=J\bar P^k$（$k\ge0$）。再左乘 $E$，得到 $EP^kJ=\bar P^k$，所以在块常值函数上，先走原链再合并与先合并再走较小的链完全一致。若不满足定理条件，(37.2) 仍给一步压缩，却不能把这一等式无条件用于多个时间步。

## 37.4　粗链 Dirichlet 能量和谱交错

令 $A=I-P$、$\bar A=I-\bar P$。两者自伴且半正定。利用 (37.2)，
$$
 \bar A=EAJ,\qquad
 \langle g,\bar A g\rangle_{\bar\pi}
                      =\langle Jg,A Jg\rangle_\pi.
 \tag{37.5}
$$
原图 Dirichlet 型为
$$
 \langle f,A f\rangle_\pi
   =\tfrac12\sum_{x,y}\pi_xP_{xy}(f(x)-f(y))^2.
$$
对于块常值 $Jg$，同块项全部为零，跨块项按 $\bar\pi_a\bar P_{ab}$ 组合恰给粗链 Dirichlet 型，与 (37.5) 一致。因此粗化在块常值势函数的能量意义上是精确的，无论是否满足动力学的精确合并条件。

把 $A$ 的特征值升序写作
$$
 0=\lambda_1<\lambda_2\le\cdots\le\lambda_{|V|},
$$
将 $\bar A$ 的升序特征值记为
$0=\bar\lambda_1<\bar\lambda_2\le\cdots\le\bar\lambda_m$。
不可约性及 Dirichlet 型证明常数方向为唯一零模，故两个第二小特征值严格正。

**定理 37.2（粗谱的交错界）。** 记 $n=|V|$。对 $k=1,\ldots,m$，
$$
 \lambda_k\le\bar\lambda_k\le\lambda_{k+n-m}.
 \tag{37.6}
$$
特别 $\bar\lambda_2\ge\lambda_2$。

**证明。** $\bar A$ 在粗空间的 Rayleigh 商，由等距嵌入 $J$ 恰等于 $A$ 限制在 $H_c$ 的 Rayleigh 商。根据 Courant–Fischer 极小最大式，
$$
 \lambda_k=\min_{\dim S=k}\max_{0\ne f\in S}
      \frac{\langle f,Af\rangle_\pi}{\|f\|_\pi^2}.
$$
将最小化限制到 $S\subseteq H_c$，其值正是 $\bar\lambda_k$，故下界成立。再用极大最小式
$\lambda_{k+n-m}=\max_{\dim S=m-k+1}\min_{0\ne f\in S}R_A(f)$，
将最大化同样限制到 $S\subseteq H_c$，其值正是 $\bar\lambda_k$，故上界成立。证毕。

粗谱隙更大，并不等于粗链能代替原链的全部收敛速度。块内慢模式可能完全被合并掉了。若精确合并成立，则 $A$ 关于 $H_c\oplus H_f$ 块对角，块常值部分的全部特征值恰为 $\bar A$ 的特征值；若 $H_f\ne\{0\}$，原链非零谱隙是粗链谱隙和细空间最小特征值的较小者。这明确区分了可见的块运动和被平均掉的内部运动。

## 37.5　一个四节点周期链的两个精确分块

考虑四节点周期环，$P=I/2+$ 两个相邻方向的转移各 $1/4$，平稳分布均匀。第一种分块取 $V_1=\{0,2\}$、$V_2=\{1,3\}$。每个节点留在自己的块内概率 $1/2$、去另一块概率 $1/2$，故精确合并，粗链矩阵为
$$
 \bar P=\begin{pmatrix}1/2&1/2\\1/2&1/2\end{pmatrix},
$$
粗谱隙 $\bar\lambda_2=1$。原链由 Fourier 计算 $P$ 的谱为 $1,1/2,1/2,0$，故 $\lambda_2=1/2$。两条同为 $1/2$ 的慢模都在细空间，因为粗常值以外的粗方向对应 $P$ 特征值零。因此仅记录奇偶块的运动，一步已达到均匀粗分布，但原图节点分布仍有块内记忆。

第二种分块取 $V_1=\{0,1\}$、$V_2=\{2,3\}$，每个节点有一个邻居在同块、一个邻居在异块，故跨块概率 $1/4$，同块概率 $3/4$。粗矩阵为
$$
 \bar P=\begin{pmatrix}3/4&1/4\\1/4&3/4\end{pmatrix};
$$
其粗谱隙 $1/2$，恰等于原谱隙。两个分块都精确合并，但观测到的粗时间尺度不同。选择分块不仅影响变量数量，还决定了哪些谱方向保留在观测内。

## 习题

<div data-mb-exercise="ch37-ex01">

**37.1　块平均方差分解。** 证明对任意 $f\in H$，
$\operatorname{Var}_\pi(f)=\operatorname{Var}_{\bar\pi}(Ef)+\|(I-\Pi)f\|_\pi^2$。

</div>

<div data-mb-exercise="ch37-ex02">

**37.2　完全图的均匀刷新。** 令 $P_{xy}=1/n$ 对任意原节点，$\pi$ 均匀。任意分块是否精确合并？写出粗转移矩阵及其谱。

</div>

<div data-mb-exercise="ch37-ex03">

**37.3　不精确的三节点分块。** 考虑
$P=\begin{pmatrix}3/4&1/4&0\\1/4&1/2&1/4\\0&1/4&3/4\end{pmatrix}$，
均匀平稳分布，分块为 $\{1,2\}$ 和 $\{3\}$。计算 $\bar P$，判断精确合并是否成立。

</div>

<div data-mb-exercise="ch37-ex04">

**37.4　两个不同初始点。** 在上一题的分块中，分别从节点一和二出发，计算下一时刻进入第二块的概率，解释为何不能使用同一 Markov 粗转移规则描述两者。

</div>

<div data-mb-exercise="ch37-ex05">

**37.5　粗谱隙与全谱隙。** 若 $n=5,m=3$ 且原 $I-P$ 升序谱为 $0,1/4,1/2,3/4,1$，利用 (37.6) 给 $\bar\lambda_2$ 和 $\bar\lambda_3$ 的范围。

</div>

[查看本章题解](SOLUTIONS.md#第三十七章)

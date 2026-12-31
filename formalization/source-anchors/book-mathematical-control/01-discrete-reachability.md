# #h-e95770fc733243c8 离散线性状态与有限步可达性

注 #h-5d38523b2dd181f3（定义 1.1 的离散线性状态递推）。固定实矩阵 $A\in\mathbb R^{n\times n}$、$B\in\mathbb R^{n\times m}$ 和初始状态 $x_0$。输入按时间顺序任取，状态按 $x_{k+1}=Ax_k+Bu_k$ 更新。空输入序列的终点是 $x_0$。

命题 #h-9fc4c51b21a63b78（有限步解）。给定任意 $N$ 和按时间顺序排列的输入，终点等于 $A^Nx_0+\sum_{j=0}^{N-1}A^{N-1-j}Bu_j$。$N=0$ 时求和为空。

注 #h-18e51fe135b2ffef（定义 1.3 的有限步可达集与可达矩阵）。$\mathcal R_N(x_0)$ 由所有长度为 $N$ 的输入序列的终点组成。可达矩阵 $C_N$ 按 $B,AB,\ldots,A^{N-1}B$ 排列列块。其列用块编号和块内编号索引，$N=0$ 时没有列。

命题 #h-978b87ad215ef07e（可达集的像公式）。$\mathcal R_N(x_0)=A^Nx_0+\operatorname{im}C_N$，其中列块按时间倒序读取输入。特别地，$\mathcal R_N(0)=\operatorname{im}C_N$，$\mathcal R_0(x_0)=\{x_0\}$。对任意固定起点，全部状态在 $N$ 步可达当且仅当 $\operatorname{rank}C_N=n$。

习题 #h-dccec0cf7b8275d9（相邻可达集相等后的稳定化）。证明 $\mathcal R_{N+1}(0)=\{Az+Bu:z\in\mathcal R_N(0),\ u\in\mathbb R^m\}$，并证明 $\mathcal R_{N+1}(0)=\mathcal R_N(0)$ 蕴含每个 $k\ge N$ 都有 $\mathcal R_k(0)=\mathcal R_N(0)$。

解答：长度 $N+1$ 的输入拆成前 $N$ 项和最后一项。反向把任意末项接到到达 $z$ 的输入后。再对 $k\ge N$ 归纳，将集合递推中的 $\mathcal R_k(0)$ 换成 $\mathcal R_N(0)$。对应教材练习 1.4（ch01-ex04）与配答（ch01-ex04-answer）。

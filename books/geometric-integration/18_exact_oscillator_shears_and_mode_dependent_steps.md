# 第十八章　已知振动频率时，三次剪切可以走到精确位置

正子步分裂的阶数障碍回答的是固定积木的问题。若系统就是谐振子，且频率已知，可以另问：能否让踢步与漂移的系数直接依赖这个频率，使一步不是四阶近似，而是到达振子的真实位置？在半周期以内，用三次剪切就能做到；当多个频率同时出现时，恰恰是各方向所需的不同剪切量，使同一套标量时间不再够用。

## 18.1 精确旋转与三个显式的子步

对 $H(q,p)=(p^2+\omega^2q^2)/2$，设 $\omega>0$，记 $z=h\omega$。Hamilton 方程 $q'=p,p'=-\omega^2q$ 给时间 $h$ 的精确矩阵
$$
R_\omega(h)=
\begin{pmatrix}
\cos z&\sin z/\omega\\
-\omega\sin z&\cos z
\end{pmatrix}.
\tag{18.1}
$$
在坐标 $(q,p)$ 的列向量上，漂移 $D(d)$ 与踢步 $K(k)$ 分别是
$$
D(d)=\begin{pmatrix}1&d\\0&1\end{pmatrix},\qquad
K(k)=\begin{pmatrix}1&0\\-k\omega^2&1\end{pmatrix}.
$$
其中 $d,k$ 是子时间。两种剪切分别来自 $T=p^2/2$、$V=\omega^2 q^2/2$ 的精确流，因而保持 $dq\wedge dp$。在以下回文中，矩阵右侧先作用，和实际先踢、再漂、再踢的次序一致。

**定理 18.1（振子的精确正剪切）。** 若 $0<h\omega<\pi$，则
$$
R_\omega(h)=K(k)D(d)K(k),\qquad
d=\frac{\sin(h\omega)}{\omega},\quad
k=\frac{\tan(h\omega/2)}{\omega}.
\tag{18.2}
$$
这组子时间唯一且都严格为正。

**证明。** 直接相乘得到
$$
K(k)D(d)K(k)=
\begin{pmatrix}
1-dk\omega^2&d\\
-2k\omega^2+dk^2\omega^4&1-dk\omega^2
\end{pmatrix}.
$$
右上角先确定 $d=\sin z/\omega>0$，对角项再确定 $k=(1-\cos z)/(\omega\sin z)=\tan(z/2)/\omega>0$。由于 $d\ne0$，行列式为一连同三个已匹配的元素迫使左下角也是（18.1）的值。反过来这两个数有限且满足匹配，故存在且唯一。

半周期处 $z=\pi$，右上角要求 $d=0$，但 $d=0$ 时乘积的对角项恒为一，不可能得到 $-I$。这是该三剪切表示的奇点，不是原流在半周期失效。拆成两个各长 $h/2$ 的子段，每段相位为 $\pi/2$，两段照（18.2）做即可。

## 18.2 这里改变了上一章的哪一条假设

小步极限中，
$$
d=h-\frac{\omega^2h^3}{6}+O(h^5),\qquad
k=\frac h2+\frac{\omega^2h^3}{24}+O(h^5).
\tag{18.3}
$$
因此漂移总时间不再是 $h$，踢步总时间也不再是 $h$；差异恰好进入原来要匹配的三次项。[上一章](17_positive_splitting_order_barrier_and_staircase_defect.md)的障碍假定两种总时间都等于 $h$，且所选长系数与 $h$ 无关，这里不符合这些假设。相反，本章直接对一个已知线性模型匹配四个矩阵元素，得到了精确流；只有还原到这个模型，该组系数才有这样的保证。

**例 18.2（相位校准也校准幅度）。** 取 $\omega=2,h=\pi/6$，则 $z=\pi/3$。公式给 $d=\sqrt3/4$、$k=1/(2\sqrt3)$。从 $(q,p)=(1,0)$ 出发，首踢给 $p=-2/\sqrt3$，漂移后 $q=1/2$，再踢给 $p=-\sqrt3$，正是 $q=\cos(\pi/3),p=-2\sin(\pi/3)$。不只零交叉和相位正确，能量也恰保持为 $2$。这是因为步进等于精确流，不是任何只修正相位的方法都自动保能。

## 18.3 不同频率要用不同的剪切系数

设 $q,p\in\mathbb R^n$，考虑
$$
H(q,p)=\tfrac12|p|^2+\tfrac12 q^{\mathsf T}\Omega^2q,
$$
其中 $\Omega$ 是实对称正定矩阵。取一个正交矩阵 $Q$ 使 $\Omega=Q\operatorname{diag}(\omega_1,\ldots,\omega_n)Q^{\mathsf T}$，$\omega_i>0$。坐标同时改为 $Q^{\mathsf T}q,Q^{\mathsf T}p$，保持 $\sum_i dq_i\wedge dp_i$ 并把能量分成独立模态。矩阵函数用同一正交对角分解定义；重特征值上函数取值相同，所以定义不依赖该子空间的正交基。

**命题 18.3（矩阵剪切与标量时间的限制）。** 若 $0<h<\pi/\max_i\omega_i$，令
$$
D_h=\Omega^{-1}\sin(h\Omega),\qquad
B_h=\Omega\tan(h\Omega/2).
\tag{18.4}
$$
先作 $p\leftarrow p-B_hq$，再作 $q\leftarrow q+D_hp$，最后再作 $p\leftarrow p-B_hq$，恰是时间 $h$ 的精确流。两剪切矩阵均对称正定。若至少有两个不同频率，则不能用一个共同漂移时间 $d$ 与一个共同踢步时间 $k$ 的原流剪切来完成同一个精确步。

**证明。** 对每个模态，（18.4）给漂移系数 $\sin(h\omega_i)/\omega_i$ 和踢步矩阵元素 $\omega_i\tan(h\omega_i/2)$。它们分别是（18.2）的 $d$ 与 $k\omega_i^2$，所以逐模精确，合起来也精确。所有频率相位都在 $(0,\pi)$，故两个矩阵的每个特征值均为正。也可以直接核对剪切的辛性：对称矩阵的余下项 $\sum_{i,j}D_{ij}dp_j\wedge dp_i$ 或 $\sum_{i,j}B_{ij}dq_i\wedge dq_j$ 两两抵消。

若用原动能、势能的共同时间，所有模态的右上角必须同为 $d$。可是函数 $s\mapsto\sin s/s$ 在 $(0,\pi)$ 严格递减：分子 $s\cos s-\sin s$ 对 $s$ 的导数为 $-s\sin s<0$、初始极限为零。两种不同频率要求的 $d=h\sin(h\omega_i)/(h\omega_i)$ 不相等，故不能同时匹配。

在固定线性模型上，事先对角化后只须逐模执行；若同时耦合很多方向，形成或应用这些矩阵函数有额外成本。若在非线性问题中把频率改成随状态变化的量，本章证明不能照搬：三次操作不再是系数固定的线性剪切，必须另验辛性和阶数。

## 习题

[查看本章题解](SOLUTIONS.md#第十八章)

<div data-mb-exercise="ch18-ex01">

**练习 18.1。** 在例 18.2 的频率和步长下，从 $(q,p)=(0,1)$ 出发，逐段计算三剪切的结果，并用（18.1）复核。

</div>

<div data-mb-exercise="ch18-ex02">

**练习 18.2。** 将（18.2）的 $d,k$ 都展开到 $h^5$ 项。计算两类总子时间各自与 $h$ 的三次偏差，并说明为什么不能把它们写成固定倍数乘以 $h$。

</div>

<div data-mb-exercise="ch18-ex03">

**练习 18.3。** 对 $h=\pi/\omega$，证明一组三剪切不能精确实现半周期；为两个等分子段写出各自的正子时间并验证整步矩阵。

</div>

<div data-mb-exercise="ch18-ex04">

**练习 18.4。** 取 $\Omega=\operatorname{diag}(1,2)$、$h=\pi/4$。算出 $D_h,B_h$，从 $q=(1,1),p=(0,0)$ 得到一步后的状态，并复算能量。

</div>

<div data-mb-exercise="ch18-ex05">

**练习 18.5。** 若 $\Omega$ 只要求实对称半正定，且非零频率仍满足相位小于 $\pi$，如何给（18.4）在零特征值处取值？证明零频模态也精确，且整个三剪切依然辛。

</div>

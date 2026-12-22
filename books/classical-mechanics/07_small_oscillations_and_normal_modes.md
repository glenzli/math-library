# 第七章　小振动与正规模

只拉开两个耦合小球中的一个再松手，另一个也会动起来。逐个跟踪小球时，两条方程彼此牵制；若分别跟踪两球一起平移和两球相向运动，问题就变成了两个独立的振子。这一步并不依赖两球完全相同。真正决定该取哪些组合的是两张表：质量矩阵和势能在平衡点的二阶导数。

## 7.1 从原方程取出线性部分

令 $q\in U\subset\mathbb R^n$，其中 $U$ 为开集。设 $M(q)$ 是光滑的实对称正定矩阵场，$V$ 是光滑实函数，Lagrange 函数为
$$
L(q,\dot q)=\tfrac12\dot q^{\mathsf T}M(q)\dot q - V(q).
$$
在平衡点 $q_0$ 有 $\nabla V(q_0)=0$。记 $M_0=M(q_0)$、$K=D^2V(q_0)$。用 $q_\varepsilon(t)=q_0+\varepsilon x(t)$ 代入 Euler–Lagrange 方程，再取 $\varepsilon$ 的一次项，可以避免把不同阶的量混在一起。具体地，其第 $i$ 个分量为
$$
\sum_j M_{ij}(q)\ddot q_j+
\sum_{j,k}(\partial_k M_{ij})(q)\dot q_k\dot q_j
-\tfrac12\sum_{j,k}(\partial_i M_{jk})(q)\dot q_j\dot q_k
+\partial_iV(q)=0.
$$
含两个速度的项在 $\varepsilon=0$ 处的一阶系数消失；$M(q_\varepsilon)\ddot q_\varepsilon$ 的一阶系数为 $M_0\ddot x$；势能梯度的一阶系数是 $Kx$。因此扰动的线性方程为
$$
M_0\ddot x+Kx=0. \tag{7.1}
$$
这里研究的是平衡点附近的**线性化方程**，不是把随位置变化的质量矩阵在原方程中一律改成常数，也没有断言线性解和非线性解在任意长时间内接近。

## 7.2 为什么要按质量选基底

找形如 $x(t)=f(t)s$ 的解，(7.1) 要求 $Ks=\lambda M_0s$，此时 $f''+\lambda f=0$。若直接使用 $K$ 的普通特征向量，质量矩阵未必也在这个基底下对角；应当用下面的对称矩阵：
$$
A=M_0^{-1/2}KM_0^{-1/2}.
$$
这里的正定平方根由实对称矩阵的谱定理给出。$A$ 是对称矩阵，取正交矩阵 $U_0$ 使 $U_0^{\mathsf T}AU_0=\Lambda$，其中 $\Lambda=\operatorname{diag}(\lambda_1,\ldots,\lambda_n)$。令 $S=M_0^{-1/2}U_0$，于是
$$
S^{\mathsf T}M_0S=I,\qquad S^{\mathsf T}KS=\Lambda.
$$
换 $x=Sa$，(7.1) 左乘 $S^{\mathsf T}$ 后成为 $a_j''+\lambda_j a_j=0$。$S$ 的第 $j$ 列就是质量内积 $\langle u,v\rangle_M=u^{\mathsf T}M_0v$ 下归一的第 $j$ 个正规模；重特征值时该子空间的正交基不唯一。

若 $\lambda_j>0$，频率是 $\omega_j=\sqrt{\lambda_j}$；若 $\lambda_j=0$，解是一次函数，初速不为零时沿该模漂移；若 $\lambda_j<0$，存在指数增长的线性解。用第六章的正则变换也能看见这三种情况。在线性模型中 $p=M_0\dot x$，把动量改成 $\pi=S^{\mathsf T}p$，就有
$$
p^{\mathsf T}dx=\pi^{\mathsf T}da,\qquad
H_2(a,\pi)=\tfrac12\sum_{j=1}^n(\pi_j^2+\lambda_j a_j^2).
$$
此变换保持标准的辛形式，因为对上面的一形式等式取外微分即可；并且 $\pi=S^{\mathsf T}M_0S\dot a=\dot a$。动量不是照搬位置分量的换基公式。

若 $K$ 正定，还能证明原来的非线性平衡在 Lyapunov 意义下稳定。选一个闭小球使 $V(q)-V(q_0)\ge c\lVert q-q_0\rVert^2$（$c>0$），且 $M(q)\succeq m_0 I$（$m_0>0$）；前一不等式由二阶 Taylor 展开，后一不等式由连续性及 $M_0$ 正定得到。减去平衡能量后的守恒量因此控制 $\lVert q-q_0\rVert^2+\lVert\dot q\rVert^2$。给定足够小的相空间球，其边界上的能量差有严格正下界，初值足够靠近平衡可使能量差低于这个下界。若轨迹离开球，就会先到达边界，违反守恒。相空间闭球紧且位于光滑方程的定义域内，局部解可继续。这是稳定性结论，不是回到平衡点的收敛性结论。若 $K$ 只有半正定，单看 (7.1) 无法作同样判断，见练习 7.4。

## 7.3 两个小球从静止松手

取两个相同的质量 $m>0$，各以劲度 $k_0>0$ 的弹簧连到一端固定支架，中间弹簧劲度为 $\kappa>0$。用各自的平衡位置为零点，势能与质量矩阵是
$$
V(x)=\tfrac{k_0}{2}(x_1^2+x_2^2)+\tfrac{\kappa}{2}(x_2-x_1)^2,\qquad
M_0=mI.
$$
此处弹簧理想线性，(7.1) 本来就是精确方程。向量 $(1,1)^{\mathsf T}$ 使中间弹簧不伸缩，对应 $\omega_+^2=k_0/m$；$(1,-1)^{\mathsf T}$ 使其伸缩加倍，对应 $\omega_-^2=(k_0+2\kappa)/m$。物理坐标的初位移 $(d,0)^{\mathsf T}$ 恰好是这两个向量各乘 $d/2$ 的和，所以初速为零时
$$
x_1(t)=\tfrac d2(\cos\omega_+t+\cos\omega_-t),\qquad
x_2(t)=\tfrac d2(\cos\omega_+t-\cos\omega_-t).
$$
这解释了为什么起初静止的另一个小球也会运动：它的两份模态振幅一开始抵消，之后因频率不同，不再一直抵消。

正规模的矩阵推导也可参阅 [David Tong 的 Classical Dynamics 讲义，第 2 节](https://www.damtp.cam.ac.uk/user/tong/dynamics/dynhtml/S2.html)。下一章先保留单自由度，看看势能不再近似为二次式时，该怎样定义一次振动的相位和频率。

## 习题

[查看本章题解](SOLUTIONS.md#第七章)

<div data-mb-exercise="ch07-ex01">

**练习 7.1。** 取 $M_0=\operatorname{diag}(1,2)$、$K=\begin{pmatrix}3&-1\\-1&3\end{pmatrix}$。求两个 $\lambda$ 和相应频率，并构造一组在质量内积下正交归一的模态。

</div>

<div data-mb-exercise="ch07-ex02">

**练习 7.2。** 在两小球模型中拆掉连向支架的弹簧，即 $k_0=0$。写出同向模与反向模的动力学。若 $x_1(0)=x_2(0)=0$、$\dot x_1(0)=v$、$\dot x_2(0)=-v$，求位置。

</div>

<div data-mb-exercise="ch07-ex03">

**练习 7.3。** 在原有两支架的模型中，在运动方程右端加连续的力 $F(t)(1,1)^{\mathsf T}$，系统由静止且无位移出发。证明反向模态不会被激发。如果改为 $F(t)(1,0)^{\mathsf T}$，写出两个模态分别满足的方程，并判断 $F$ 不恒为零时哪几个模态会运动。

</div>

<div data-mb-exercise="ch07-ex04">

**练习 7.4。** 一维机械系统的质量为 $m>0$，分别取 $V(x)=x^4$ 与 $V(x)=-x^4$。证明两者在原点的线性化相同，而原点的非线性稳定性相反。

</div>

<div data-mb-exercise="ch07-ex05">

**练习 7.5。** 设 $S$ 是任意实可逆矩阵，从旧的正则坐标 $(x,p)$ 定义 $a=S^{-1}x$。分别计算用 $\pi=S^{\mathsf T}p$ 和用 $\widetilde\pi=S^{-1}p$ 时新变量间的 Poisson 括号。后者何时也正则？用 $S=(2)$ 给出一维反例。

</div>

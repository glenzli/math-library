# 第三十八章　原方程已经离散成一步，反向灵敏度为什么不能另选一张表

对常微分方程作数值离散后，若目标是计算离散终点对初值的导数，就必须对已经执行的数值步求导。直接将连续伴随方程用同一个数值格式积分，通常会得到另一个量。本章通过切向微分与逆向协向量的精确配对，推导任意 Runge–Kutta 步的离散伴随公式，同时解释它为何恰是一种分区辛共轭步。

## 38.1 连续协切提升与离散协切提升

给定光滑自治方程 $q'=f(q)$，其变分方程为 $\delta q'=Df(q)\delta q$。若让协向量 $p$ 满足

$$
p'=-Df(q)^{\mathsf T}p,
$$

则 $\frac{d}{dt}(p^{\mathsf T}\delta q)=0$。这组位置和协向量方程是 Hamilton 函数 $H(q,p)=p^{\mathsf T}f(q)$ 的正则 Hamilton 系统。

现在固定一步数值映射 $q_+=\Phi_h(q)$。在 $\Phi_h$ 为局部微分同胚的区域，唯一要求 $p_+^{\mathsf T}\delta q_+=p^{\mathsf T}\delta q$ 对一切 $\delta q$ 成立的协向量映射为

$$
\boxed{
p=D\Phi_h(q)^{\mathsf T}p_+,
\qquad
p_+=D\Phi_h(q)^{-\mathsf T}p.
}
\tag{38.1}
$$

前一式直接表示给终端目标梯度 $p_+$ 时如何反向求初端梯度，即使 $D\Phi_h$ 不可逆，仍能作这种反向导数计算；后一式需要可逆性。对于足够小的光滑一致 Runge–Kutta 步，有 $\Phi_h(q)=q+O(h)$ 且 $D\Phi_h=I+O(h)$，局部可逆。

此升维映射保持正则一形式 $\theta=p^{\mathsf T}dq$，因为拉回 $p_+^{\mathsf T}dq_+=p_+^{\mathsf T}D\Phi_h\,dq=p^{\mathsf T}dq$。于是也保持其外微分的负值即辛形式 $\omega$。这就是离散映射的协切提升，并不依赖先选哪个连续伴随方程的离散表。

## 38.2 从已经算出的阶段反向传播

设原方程用任意 Runge–Kutta 表 $(A,b)$，

$$
Q_i=q+h\sum_j a_{ij}K_j,\quad
K_i=f(Q_i),\quad q_+=q+h\sum_i b_iK_i .
\tag{38.2}
$$

记 $J_i=Df(Q_i)$。变化量满足 $\delta K_i=J_i(\delta q+h\sum_j a_{ij}\delta K_j)$。要计算终端协向量 $p_+$ 通过 (38.2) 拉回所得的 $p$，定义辅助协向量 $v_i$，满足

$$
\boxed{
v_i=h b_i p_++h\sum_j a_{ji}J_j^{\mathsf T}v_j .
}
\tag{38.3}
$$

若原表显式（$a_{ij}=0$ 对 $j\ge i$），该式可按阶段指标从大到小递推，因为右侧额外项只涉及 $j>i$。隐式表则在小步长下解一个线性方程；它与原阶段方程的线性化转置具有对应的可逆条件。

**定理 38.1。** 由 (38.3) 算出的初端协向量为

$$
\boxed{
p=p_++\sum_i J_i^{\mathsf T}v_i .
}
\tag{38.4}
$$

该式给精确的离散 Jacobian 转置作用，不是连续伴随的某个阶数近似。

**证明。** 取任意初值变化 $\delta q$，端点配对为

$$
p_+^{\mathsf T}\delta q_+
=p_+^{\mathsf T}\delta q+
\sum_i(hb_ip_+)^{\mathsf T}\delta K_i .
$$

用 (38.3) 将 $h b_i p_+$ 换为 $v_i-h\sum_j a_{ji}J_j^{\mathsf T}v_j$，再交换双重求和的指标，得到

$$
p_+^{\mathsf T}\delta q+
\sum_i v_i^{\mathsf T}
\left(\delta K_i-h J_i\sum_j a_{ij}\delta K_j\right)
=\left(p_++\sum_i J_i^{\mathsf T}v_i\right)^{\mathsf T}\delta q .
$$

最后一步由原阶段线性化。故对每个 $\delta q$ 等于 $p^{\mathsf T}\delta q$，即 (38.4) 与 (38.1) 完全一致。$\square$

(38.3) 的形式并不要求各 $b_i\ne0$。一个输出权重为零的阶段可能通过其他阶段影响输出，所以不能据 $b_i=0$ 就丢掉它的逆向传播。

## 38.3 非零权重时的分区辛共轭表

若 $h\ne0$、所有 $b_i\ne0$，令 $v_i=h b_i P_i$。于是 (38.3)、(38.4) 化为

$$
\begin{aligned}
P_i&=p_++h\sum_j\frac{b_j}{b_i}a_{ji}J_j^{\mathsf T}P_j,\\
p&=p_++h\sum_j b_j J_j^{\mathsf T}P_j .
\end{aligned}
$$

用第二式消去 $p_+$，得

$$
\begin{aligned}
P_i&=p-h\sum_j
\left(b_j-\frac{b_j}{b_i}a_{ji}\right)J_j^{\mathsf T}P_j,\\
p_+&=p-h\sum_j b_j J_j^{\mathsf T}P_j .
\end{aligned}
\tag{38.5}
$$

右侧括号正是[上一章](37_partitioned_runge_kutta_and_symplectic_conjugate_tableaux.md)的辛共轭 $\hat a_{ij}$。对 $H(q,p)=p^{\mathsf T}f(q)$，原 $q$ 阶段从来不依赖 $p$，其共轭表所算的 $p$ 阶段恰由 (38.5) 给出。因此，即使原 Runge–Kutta 表不可能在任意 Hamilton 系统中单独保辛，它与共轭表联合用于协切提升 Hamilton 函数时，仍给出真正的离散协切提升。

从这一角度看，先推导连续伴随再离散只有在选择了与原离散方法严格匹配的合适阶段系数时，才会成为先离散再求导的精确结果。

## 38.4 一个能够完全手算的误差来源

取标量方程 $q'=\lambda q$。显式 Euler 原步为 $q_+=(1+h\lambda)q$。若 $1+h\lambda\ne0$，其精确离散协切提升由 (38.1) 是

$$
p_+=(1+h\lambda)^{-1}p .
$$

若位置和连续伴随 $p'=-\lambda p$ 都改用普通显式 Euler，则得到 $p_+=(1-h\lambda)p$，联合映射的面积乘子为 $1-h^2\lambda^2$；除特殊情况外并非一。两种计算在 $h$ 的一次项相同，但对实际执行的离散步灵敏度并不相等。

再取两阶段 Heun 原步，线性稳定函数 $R(z)=1+z+z^2/2$、$z=h\lambda$。正确的离散终点传播为 $q_+=R(z)q,p_+=R(z)^{-1}p$。若将原表直接用于连续伴随，则 $p_+=R(-z)p$，面积乘子

$$
R(z)R(-z)=1+\frac{z^4}{4}.
$$

该误差的阶数虽然较高，却不是精确协切提升；它会随多步乘积累积。这个反例不依赖非线性阶段求解误差，甚至用精确算术也会出现。

实际有多个不同步长或不同原表时，端点复合映射为 $\Phi_{N-1}\circ\cdots\circ\Phi_0$。由链式法则，逐步以最终协向量开始逆序执行 (38.3)、(38.4) 正是总复合映射的 Jacobian 转置。前提是使用同一组原步、同一阶段分支及实际计算时的参数；如果改变步长决策、接受或拒绝步骤的逻辑，并希望也对该决策求导，就必须另行处理这份依赖，不能仅使用固定步长的公式。

## 习题

<div data-mb-exercise="ch38-ex01">

**练习 38.1。** 对任意光滑 $f$ 的显式 Euler 原步，写出 (38.3)、(38.4) 并核对其精确离散伴随公式。若 $I+hDf(q)$ 可逆，求给定初始 $p$ 时的 $p_+$。

</div>

<div data-mb-exercise="ch38-ex02">

**练习 38.2。** 对显式中点表 $a_{21}=1/2,b_1=0,b_2=1$（其他 $a_{ij}=0$）及 $f(q)=q^2$，用 (38.3)、(38.4) 求给定 $p_+$ 时的 $p$；再独立对端点映射直接求导。为何即使 $b_1=0$ 也不能删除 $v_1$？

</div>

<div data-mb-exercise="ch38-ex03">

**练习 38.3。** 对标量线性方程及 Heun 原步，求精确离散协切提升。如果误用同一 Heun 表推进连续伴随，写出每步的面积乘子；常步长重复 $N$ 步后该乘子是多少？

</div>

<div data-mb-exercise="ch38-ex04">

**练习 38.4。** 设三次数值步的 Jacobian 分别为 $M_0,M_1,M_2$（按原轨迹的顺序），求复合映射的反向梯度矩阵，并证明正确协切提升逐步精确保 $p^{\mathsf T}\delta q$，不要求这些矩阵彼此可交换。

</div>

<div data-mb-exercise="ch38-ex05">

**练习 38.5。** 对隐式中点原步 $q_+=q+h f((q+q_+)/2)$，令 $J=Df((q+q_+)/2)$。求端点 Jacobian；计算由 (38.5) 所得的伴随表，证明所得 $p_+$ 恰为 (38.1)。

</div>

[查看本章题解](SOLUTIONS.md#第三十八章)

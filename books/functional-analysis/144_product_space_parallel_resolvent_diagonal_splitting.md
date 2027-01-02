# 第一百四十四章 有限和单调包含式的积空间并行预解与对角分裂

对于三个或更多极大单调关系，直接复合二算子分裂映射一般不能保持原和包含的解集。可在积空间中分别引入各关系的变量，并通过对角约束使各坐标表示同一原变量。本章推导这一积空间变换及其并行迭代，并说明权重在预解参数及对偶关系值中的作用。

## 144.1 加权积空间与对角法锥

设 $H$ 为实 Hilbert 空间，$A_i:H\rightrightarrows H$（$1\le i\le m$）均极大单调，$m\ge2$。考虑原包含
$$
0\in\sum_{i=1}^m A_i u .
$$
和关系由集合的 Minkowski 和定义，即存在 $a_i\in A_i u$ 且 $\sum_i a_i=0$；本章假设存在这样的解及关系值分解，不假定和关系本身极大单调。取固定权重 $\omega_i>0$、$\sum_i\omega_i=1$，在积空间 $\mathcal H=H^m$ 取
$$
\langle X,Y\rangle_\omega=\sum_i\omega_i\langle x_i,y_i\rangle,\quad
D=\{(u,\ldots,u):u\in H\}.
$$
由于 $m$ 有限且 $\omega_i>0$，加权积范数与通常有限积范数等价：$\min_i\omega_i\sum_i\|x_i\|^2\le\|X\|_\omega^2\le\max_i\omega_i\sum_i\|x_i\|^2$，故 $\mathcal H$ 完备。$D$ 是闭线性子空间。对 $X=(x_i)_i$ 令 $z=\sum_i\omega_i x_i$、$Z=(z,\ldots,z)$，则任取 $u\in H$，有 $\langle X-Z,(u,\ldots,u)\rangle_\omega=\langle\sum_i\omega_i x_i-z,u\rangle=0$，故 $X-Z\perp_\omega D$，即 $P_DX=Z$。若 $X\in D$，由于 $D$ 为线性空间，可在法锥不等式中取 $Y=X\pm W$（$W\in D$）而得 $N_D(X)=D^\perp_\omega$；再由加权内积定义即得
$$
N_D(X)=
\begin{cases}
D^\perp_\omega=\{Y:\sum_i\omega_i y_i=0\},&X\in D,\\
\varnothing,&X\notin D .
\end{cases}
$$
因为在 $D$ 内任意两个图点的单调配对为零，$N_D$ 单调。对任意 $X$，作分解 $P_DX+(I-P_D)X$，可知 $I+\gamma N_D$ 满射（$\gamma>0$），其预解为 $P_D$。由 Minty 判据，它极大单调。

再定义积关系
$$
\mathcal A(X)=\prod_{i=1}^m \omega_i^{-1}A_i x_i.
$$
加权内积下的单调不等式逐分量消去 $\omega_i$ 与 $\omega_i^{-1}$；预解按坐标分别计算
$$
J_{\gamma\mathcal A}(X)=
\big(J_{(\gamma/\omega_1)A_1}x_1,\ldots,J_{(\gamma/\omega_m)A_m}x_m\big).
$$
每个坐标的原关系 $A_i$ 极大单调，故 $I+(\gamma/\omega_i)A_i$ 在 $H$ 上满射；逐坐标选取预解点即知 $I+\gamma\mathcal A$ 在 $\mathcal H$ 上满射。结合积关系的单调性，由 Minty 定理得 $\mathcal A$ 极大单调。

## 144.2 原包含式与积空间包含式的等价性

若 $0\in N_D(X)+\mathcal A(X)$，则 $X=(u,\ldots,u)\in D$，且存在 $b_i\in\omega_i^{-1}A_i u$，使 $-B=(-b_1,\ldots,-b_m)\in D^\perp_\omega$。于是 $\sum_i\omega_i b_i=0$，故取 $a_i=\omega_i b_i$ 得到原包含式的分解 $\sum_i a_i=0,a_i\in A_i u$。

反之，若有原分解，取 $X=(u,\ldots,u)$ 及 $B=(a_i/\omega_i)_i$，则 $B\in\mathcal A(X)$ 且 $-B\in N_D(X)$，从而得到积空间包含式的解。因此
$$
\boxed{0\in\sum_i A_i u\iff 0\in N_D(X)+\mathcal A(X),\quad X=(u,\ldots,u).}
$$
权重 $\omega_i$ 确定积空间的内积和预解参数，并不改变原包含式；如果直接定义 $\mathcal A=\prod_i A_i$ 又采用不等权内积，则所得为 $\sum_i\omega_i A_i$ 的包含，其解集一般与原问题不同。

## 144.3 并行预解迭代及主序列的收敛

应用第143章于积空间关系 $N_D$（第一关系）与 $\mathcal A$（第二关系）。取固定 $\gamma>0$、$0<\lambda<2$。若积迭代变量为 $X_k=(x_{1,k},\ldots,x_{m,k})$，两个影子及松弛步为
$$
\begin{aligned}
z_k&=\sum_{i=1}^m\omega_i x_{i,k},\\
q_{i,k}&=J_{(\gamma/\omega_i)A_i}(2z_k-x_{i,k}),\\
x_{i,k+1}&=x_{i,k}+\lambda(q_{i,k}-z_k).
\end{aligned}
$$
计算加权平均值后，以 $2z_k-x_{i,k}$ 为各坐标输入，分别求解预解，各坐标可并行执行并更新。由于 $z_k$ 是第一个影子 $P_DX_k$ 的公共坐标，由第143章得 $X_k\rightharpoonup X_*$，$z_k\rightharpoonup u_*$，且 $q_{i,k}-z_k\to0$ 于范数。$u_*$ 为原包含式的解。

相应关系值可表示为：
$$
a_{i,k}=\frac{\omega_i}{\gamma}(2z_k-x_{i,k}-q_{i,k})\in A_iq_{i,k}.
$$
由 $\sum_i\omega_i x_{i,k}=z_k$、权重归一，
$$
\sum_i a_{i,k}=\frac1\gamma(z_k-\sum_i\omega_iq_{i,k}).
$$
记积空间残差 $\rho_k=(\sum_i\omega_i\|q_{i,k}-z_k\|^2)^{1/2}$。则
$$
\left\|\sum_i a_{i,k}\right\|\le\rho_k/\gamma,\quad
\|q_{i,k}-z_k\|\le\rho_k/\sqrt{\omega_i},\quad
\rho_{N-1}\le\frac{\|X_0-X_*\|_\omega}{\sqrt{\lambda(2-\lambda)N}}.
$$
由 $\|\sum_i a_{i,k}\|=\gamma^{-1}\|\sum_i\omega_i(z_k-q_{i,k})\|\le\gamma^{-1}(\sum_i\omega_i\|z_k-q_{i,k}\|^2)^{1/2}$ 得第一个不等式；由各平方项非负得第二个不等式；第三个不等式为第143章在加权 Hilbert 空间应用于固定点 $X_*$ 的末项残差估计，其中 $N\ge1$。由此得到两类有限步残差：影子坐标与公共变量之间的距离，以及关系值之和的范数。注意各 $a_{i,k}$ 属于 $A_iq_{i,k}$ 而非必然属于 $A_i z_k$，尤其当定义域不同或某些关系多值时，不能把这一估计视作公共点处的真实和关系残差估计；它是分裂图上的一致性与和关系值残差。

固定点与原包含式的关系值分解的对应如下：若 $X_*$ 固定，则 $q_i=u_*=z_*$，有
$$
a_i=\frac{\omega_i}{\gamma}(u_*-x_{i,*})\in A_i u_*,\qquad \sum_i a_i=0.
$$
反之，对任一原解分解，取 $x_{i,*}=u_*-\gamma a_i/\omega_i$。加权平均为 $u_*$，而 $2u_*-x_{i,*}=u_*+\gamma a_i/\omega_i$，由预解定义得 $q_i=u_*$，故为不动点。因此固定点的各分量一般不相同，各影子点一致，而分量偏移对应关系值。

## 144.4 单分量强单调条件下公共影子的强收敛

设某个 $A_j$ 为 $\mu$-强单调（$\mu>0$），其余关系单调即可。原包含式的解唯一，若 $(u,(a_i))$ 与 $(v,(b_i))$ 均满足原包含式及其关系值分解的条件，则
$$
0=\sum_i\langle u-v,a_i-b_i\rangle\ge\mu\|u-v\|^2.
$$
记固定点对应分解 $a_i^*$，即 $a_i^*\in A_i u_*$、$\sum_i a_i^*=0$。由各关系的单调性与第 $j$ 项的强单调性得
$$
\mu\|q_{j,k}-u_*\|^2
\le\sum_i\langle q_{i,k}-u_*,a_{i,k}-a_i^*\rangle.
$$
将每个 $q_{i,k}-u_*$ 分解为 $q_{i,k}-z_k$ 与 $z_k-u_*$ 后，右端等于
$$
\sum_i\langle q_{i,k}-z_k,a_{i,k}-a_i^*\rangle
+\left\langle z_k-u_*,\sum_i a_{i,k}\right\rangle\longrightarrow0,
$$
因为迭代变量与关系值有界，且上一节的两类残差均在范数下趋于零。故 $q_{j,k}\to u_*$ 于范数，与 $q_{j,k}-z_k\to0$ 结合可得 $z_k\to u_*$，所有其他 $q_{i,k}$ 也强收敛。此处不要求积关系 $\mathcal A$ 在全部坐标上强单调，单个分量的强单调性与一致性残差已足以保证公共影子点强收敛。

## 144.5 凸泛函极小化与凸集交问题

若 $A_i=\partial f_i$，其中 $f_i:H\to(-\infty,+\infty]$ 是正常（至少一点有限）、范数下半连续凸函数，由第141章，$J_{t A_i}=\operatorname{prox}_{t f_i}$。算法每一坐标只求一个近端问题。只要存在某 $u$ 及 $a_i\in\partial f_i(u)$ 使 $\sum_i a_i=0$，逐项次梯度不等式相加即知 $u$ 最小化 $\sum_i f_i$。但反过来，从任意最小点推出这种分解需要适当的次微分和法则条件；本章不把没有证据的最小点直接转换为固定点存在性。

特别地，若 $f_i=\iota_{C_i}$ 为非空闭凸集 $C_i$ 的示性函数（集合内为零，外部为 $+\infty$），则对每个 $t>0$，$\operatorname{prox}_{t f_i}=P_{C_i}$。若交集非空，对于其中任一点 $u$，各法锥均包含零向量，故取 $a_i=0$ 即给出原包含式的一个解及分解。由前述收敛定理，公共影子序列弱收敛于某个交集点；若要保证该极限是初始公共变量在交集上的度量投影，还需额外的投影选择机制或假设，本证明不提供此结论。

考虑一维二次函数例：取 $f_i(u)=c_i(u-b_i)^2/2$，$c_i>0$，则
$$
u_*=\frac{\sum_i c_ib_i}{\sum_i c_i},\qquad
J_{(\gamma/\omega_i)A_i}(r)=\frac{r+(\gamma c_i/\omega_i)b_i}{1+\gamma c_i/\omega_i}.
$$
这里 $A_i(u)=c_i(u-b_i)$，故 $\sum_i A_i(u)=u\sum_i c_i-\sum_i c_i b_i$，唯一零点为上式中的 $u_*$。若令 $a_i^*=c_i(u_*-b_i)$ 及 $x_{i,*}=u_*-\gamma a_i^*/\omega_i$，则 $\sum_i\omega_i x_{i,*}=u_*-\gamma\sum_i a_i^*=u_*$；并且 $2u_*-x_{i,*}=u_*+\gamma c_i(u_*-b_i)/\omega_i$，代入相应预解公式得 $q_i=[u_*+\gamma c_i(u_*-b_i)/\omega_i+(\gamma c_i/\omega_i)b_i]/[1+\gamma c_i/\omega_i]=u_*$。所以该点为不动点，原二次目标的极小点不受权重选择影响。

![两坐标加权积空间的对角投影与反射](assets/ch144-weighted-diagonal-reflection.svg)

图144.1　取习题144.5中的两个二次函数与权重，图示积空间不动点、共同影子、反射输入和各坐标预解的数值关系。图示正交性依加权内积定义，并非欧氏平面中的直角。

## 习题

<div data-mb-exercise="ch144-ex01">

证明加权积空间中对角投影、对角法锥与缩放积关系的极大单调性及预解公式。

</div>
<div data-mb-exercise="ch144-ex02">

证明原和包含与对角积空间包含等价，说明省去 $\omega_i^{-1}$ 对原包含式的影响。

</div>
<div data-mb-exercise="ch144-ex03">

推导并行预解迭代、固定点的关系值分解及有限步的一致性残差及关系值和的残差估计。

</div>
<div data-mb-exercise="ch144-ex04">

若一个分量强单调，证明原包含式解的唯一性及公共影子序列的强收敛性；说明无须假设积关系在整个积空间强单调。

</div>
<div data-mb-exercise="ch144-ex05">

取两一维函数 $f_1(u)=u^2/2,f_2(u)=(u-3)^2$，权重 $(1/3,2/3)$，$\gamma=1$。求原包含式的解及关系值分解、积空间固定点，代入并行迭代公式验证；并确定未缩放积关系对应的加权优化目标。

</div>

[本章习题解答](SOLUTIONS.md#第一百四十四章)

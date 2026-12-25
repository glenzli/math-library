# 第一百四十四章 有限个单调关系之和的积空间并行预解与对角分裂

对于三个以上的极大单调关系，随意反复套用两关系的分裂公式并不等于原来的和包含。一个直接的办法是把每个关系的变量放在独立坐标中，再用一个对角约束强制各坐标代表同一原变量。本章精确推导这一积空间变换及其并行迭代，并说明权重如何进入预解及真实对偶证书。

## 144.1 加权积空间与对角法锥

设 $H$ 为实 Hilbert 空间，$A_i:H\rightrightarrows H$（$1\le i\le m$）均极大单调，$m\ge2$。考虑原包含
$$
0\in\sum_{i=1}^m A_i u .
$$
和关系按集合的 Minkowski 和理解，即存在 $a_i\in A_i u$ 且 $\sum_i a_i=0$；本章假设这种解与分解确实存在，不假定和关系本身极大单调。选固定权重 $\omega_i>0$、$\sum_i\omega_i=1$，在积空间 $\mathcal H=H^m$ 取
$$
\langle X,Y\rangle_\omega=\sum_i\omega_i\langle x_i,y_i\rangle,\quad
D=\{(u,\ldots,u):u\in H\}.
$$
$D$ 是闭线性子空间，其正交投影把全部坐标设为同一个加权平均。事实上 $Z=(z,\ldots,z)$、$z=\sum_i\omega_i x_i$ 满足 $X-Z\perp_\omega D$，故 $P_D X=Z$。相应法锥关系为
$$
N_D(X)=
\begin{cases}
D^\perp_\omega=\{Y:\sum_i\omega_i y_i=0\},&X\in D,\\
\varnothing,&X\notin D .
\end{cases}
$$
因为在 $D$ 内任意两个图点的单调配对为零，$N_D$ 单调。对任意 $X$，分解成 $P_DX+(I-P_D)X$，说明 $I+\gamma N_D$ 满射（$\gamma>0$），其预解等于 $P_D$。由 Minty 判据，它极大单调。

再定义积关系
$$
\mathcal A(X)=\prod_{i=1}^m \omega_i^{-1}A_i x_i.
$$
加权内积下的单调不等式逐分量恰消掉 $\omega_i$ 与 $\omega_i^{-1}$；预解逐个坐标求解
$$
J_{\gamma\mathcal A}(X)=
\big(J_{(\gamma/\omega_1)A_1}x_1,\ldots,J_{(\gamma/\omega_m)A_m}x_m\big).
$$
每项在全空间有定义，故满射与单调性再由 Minty 定理说明 $\mathcal A$ 极大单调。

## 144.2 为什么与原问题严格等价

若 $0\in N_D(X)+\mathcal A(X)$，则 $X=(u,\ldots,u)\in D$，且存在 $b_i\in\omega_i^{-1}A_i u$，使 $-B=(-b_1,\ldots,-b_m)\in D^\perp_\omega$。于是 $\sum_i\omega_i b_i=0$，即取 $a_i=\omega_i b_i$ 给出原包含的分解 $\sum_i a_i=0,a_i\in A_i u$。

反向若有原分解，取 $X=(u,\ldots,u)$ 及 $B=(a_i/\omega_i)_i$，则 $B\in\mathcal A(X)$ 且 $-B\in N_D(X)$，给积空间解。因此
$$
\boxed{0\in\sum_i A_i u\iff 0\in N_D(X)+\mathcal A(X),\quad X=(u,\ldots,u).}
$$
权重 $\omega_i$ 只是空间与预解的选择，并未修改原目标；如果直接定义 $\mathcal A=\prod_i A_i$ 又采用不等权内积，则得到的是 $\sum_i\omega_i A_i$ 的包含，不一定是原问题。

## 144.3 并行预解与主变量收敛

应用第143章于积空间关系 $N_D$（第一个）、$\mathcal A$（第二个）。取固定 $\gamma>0$、$0<\lambda<2$。若积迭代变量为 $X_k=(x_{1,k},\ldots,x_{m,k})$，两个影子及松弛步为
$$
\begin{aligned}
z_k&=\sum_{i=1}^m\omega_i x_{i,k},\\
q_{i,k}&=J_{(\gamma/\omega_i)A_i}(2z_k-x_{i,k}),\\
x_{i,k+1}&=x_{i,k}+\lambda(q_{i,k}-z_k).
\end{aligned}
$$
只需一次加权平均后，将 $2z_k-x_{i,k}$ 交给各坐标的独立预解即可并行执行，之后各自更新。由于 $z_k$ 是第一个影子 $P_DX_k$ 的公共坐标，第143章给 $X_k\rightharpoonup X_*$，$z_k\rightharpoonup u_*$，且 $q_{i,k}-z_k\to0$ 强收敛。$u_*$ 为原包含解。

可把剩余量写成实际关系值：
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
第一式由带权 Cauchy–Schwarz，后一式来自第143章。这样在每个有限步得到两种残差：各坐标离共同变量的距离，以及证据关系值之和。由于关系可能多值且定义域不同，有限步时不能把证据 $a_{i,k}\in A_iq_{i,k}$ 自动写为 $a_{i,k}\in A_i z_k$。

固定点的完整分解也清楚：若 $X_*$ 固定，则 $q_i=u_*=z_*$，有
$$
a_i=\frac{\omega_i}{\gamma}(u_*-x_{i,*})\in A_i u_*,\qquad \sum_i a_i=0.
$$
反向对于任一原解分解，取 $x_{i,*}=u_*-\gamma a_i/\omega_i$。加权平均为 $u_*$，而 $2u_*-x_{i,*}=u_*+\gamma a_i/\omega_i$，预解恰给 $q_i=u_*$，因而确为固定点。这说明迭代变量一般不形成一致点；一致的是影子，而分量偏移保留了关系值信息。

## 144.4 一个分量强单调即可使公共影子强收敛

设某个 $A_j$ 为 $\mu$-强单调（$\mu>0$），其他关系只需单调。原包含解唯一，因为若 $(u,(a_i))$ 与 $(v,(b_i))$ 都满足关系及和为零，则
$$
0=\sum_i\langle u-v,a_i-b_i\rangle\ge\mu\|u-v\|^2.
$$
在迭代中，设固定点对应分解 $a_i^*$，即 $a_i^*\in A_i u_*$、$\sum_i a_i^*=0$。由各关系的单调性与第 $j$ 项的强单调性，
$$
\mu\|q_{j,k}-u_*\|^2
\le\sum_i\langle q_{i,k}-u_*,a_{i,k}-a_i^*\rangle.
$$
将每个 $q_{i,k}-u_*$ 拆成 $q_{i,k}-z_k$ 与 $z_k-u_*$ 后，右侧为
$$
\sum_i\langle q_{i,k}-z_k,a_{i,k}-a_i^*\rangle
+\left\langle z_k-u_*,\sum_i a_{i,k}\right\rangle\longrightarrow0,
$$
因为迭代变量与关系值有界，且上一节两个残差均强趋零。故 $q_{j,k}\to u_*$ 强收敛，与 $q_{j,k}-z_k\to0$ 合起来得 $z_k\to u_*$，所有其他 $q_{i,k}$ 也强收敛。这里不要求完整积关系 $\mathcal A$ 在全部坐标上强单调，只要一个坐标的强性加上一致残差即可。

## 144.5 凸函数与约束的实际解释

若 $A_i=\partial f_i$，其中 $f_i$ 是适当下半连续凸函数，由第141章，$J_{t A_i}=\operatorname{prox}_{t f_i}$。算法每一坐标只求一个近端问题。只要存在某 $u$ 及 $a_i\in\partial f_i(u)$ 使 $\sum_i a_i=0$，逐项次梯度不等式相加即知 $u$ 最小化 $\sum_i f_i$。但反过来，从任意最小点推出这种分解需要适当的次微分和法则条件；本章不把没有证据的最小点直接转换为固定点存在性。

特殊地，若 $f_i=\iota_{C_i}$ 是非空闭凸集的示性函数，则 $\operatorname{prox}_{t f_i}=P_{C_i}$ 与 $t>0$ 无关；当交集非空，在交集点取所有法锥值为零就有分解，故算法求得公共可行点。此时并行投影迭代可以由统一公式实现。不过任意初始点的共同影子弱极限不一定是到交集的最近点，最近点问题若有额外要求需另外分析。

一个一维校验：取 $f_i(u)=c_i(u-b_i)^2/2$，$c_i>0$，则
$$
u_*=\frac{\sum_i c_ib_i}{\sum_i c_i},\qquad
J_{(\gamma/\omega_i)A_i}(r)=\frac{r+(\gamma c_i/\omega_i)b_i}{1+\gamma c_i/\omega_i}.
$$
这里 $a_i^*=c_i(u_*-b_i)$，因此 $x_{i,*}=u_*-\gamma c_i(u_*-b_i)/\omega_i$。直接代入平均和近端公式得到相同 $u_*$，说明权重改变算法坐标和预解参数，但没有改变真正的二次问题最小点。

## 习题

<div data-mb-exercise="ch144-ex01">

证明加权积空间中对角投影、对角法锥与缩放积关系的极大单调性及预解公式。

</div>
<div data-mb-exercise="ch144-ex02">

证明原和包含与对角积空间包含等价，具体说明遗漏 $\omega_i^{-1}$ 会改变什么目标。

</div>
<div data-mb-exercise="ch144-ex03">

推导并行预解迭代、固定点的关系值分解及有限步一致性和关系值和的残差证书。

</div>
<div data-mb-exercise="ch144-ex04">

若一个分量强单调，证明原解唯一和所有公共影子强收敛；说明为何不需要积关系在整个积空间强单调。

</div>
<div data-mb-exercise="ch144-ex05">

取两一维函数 $f_1(u)=u^2/2,f_2(u)=(u-3)^2$，权重 $(1/3,2/3)$，$\gamma=1$。求原解与关系值分解、积空间固定点，代入并行公式核对；再解释未缩放积关系的加权目标有何不同。

</div>

[本章习题解答](SOLUTIONS.md#第一百四十四章)

# 第三十二章　越过平方根的远尾，何时仍由同一份方差支配

长时间记账时，问「多出几个常见波动单位」和问「长期平均偏离固定数值」，是在用不同刻度看同一份数据。前者由中心极限给出，后者可能走进完整的大偏差区。中间还有一段：偏移已经比平方根大得多，但相对总时间仍在缩小。要在这一段求出对数概率，单凭中心极限来读正态尾不够。本章用小幅倾斜重新计算指数账，推出中间尺度的二次型，并说明协方差退化时哪些方向在这把尺上根本够不到。

## 32.1 保留每一次跳转的指数权重

沿用[上一章](31_joint_jump_reward_covariance_and_central_limit.md)的记号。给 $\theta\in\mathbb R^d$ 定义矩阵 $K_\theta$，其作用为
$$
 (K_\theta f)(i)=
   \sum_{j\ne i} q_{ij}\bigl[e^{\theta^{\mathsf T}w_{ij}}f(j)-f(i)\bigr]
       +(\theta^{\mathsf T}r_i)f(i).
 \tag{32.1}
$$
注意 $K_\theta$ 的第 $i$ 个对角元为 $-\sum_jq_{ij}+\theta^{\mathsf T}r_i$，不能把退出率也乘上跳权。没有跳跃本来就是一段概率，不能给它记上一次跳跃的报酬。

**引理 32.1（小倾斜下的指数增长）。** 存在零点的一邻域及实解析特征值 $\Lambda(\theta)$、实解析列向量 $v_\theta>0$，满足 $K_\theta v_\theta=\Lambda(\theta)v_\theta$、$\pi v_\theta=1$、$v_0=\mathbf1$、$\Lambda(0)=0$。对该邻域内充分小的 $\theta$、任意 $T\ge0$ 和任意初态，统一有
$$
 \log E_i\exp(\theta^{\mathsf T}A_T)
     =T\Lambda(\theta)+O(\|\theta\|),\qquad
 \Lambda(\theta)=\theta^{\mathsf T}m+
                 \tfrac12\theta^{\mathsf T}\Sigma\theta+O(\|\theta\|^3).
 \tag{32.2}
$$

**证明。** 首先，把前一小段或第一跳从指数期望中拆出，得到向量 $F(T)_i=E_i\exp(\theta^{\mathsf T}A_T)$ 服从 $F'(T)=K_\theta F(T)$、$F(0)=\mathbf1$。具体地，在一小段内无跳给对角项，有一次向 $j$ 跳给 $q_{ij}e^{\theta^{\mathsf T}w_{ij}}$；匀速化候选数带指数矩，至少两跳对一阶差分的余项为 $O(a^2)$，而 $F$ 在固定有界时间上有界。因而 $F(T)=e^{T K_\theta}\mathbf1$。

要从零点继续特征对，把方程组 $K_\theta v=\Lambda v$、$\pi v=1$ 在 $(\theta,v,\Lambda)=(0,\mathbf1,0)$ 处线性化。对未知增量 $(z,b)$ 的作用为 $(Qz-b\mathbf1,\pi z)$，可先左乘 $\pi$ 决定 $b$，再用 Poisson 解及归一化唯一确定 $z$。解析隐函数定理给出所求局部对，$v_\theta=\mathbf1+O(\|\theta\|)$ 保证正性。$K_\theta$ 加足量对角常数后逐元非负，故其指数保持逐坐标次序。将 $\mathbf1$ 夹在 $v_\theta/\max_i v_\theta(i)$ 和 $v_\theta/\min_i v_\theta(i)$ 之间，再用 $e^{T K_\theta}v_\theta=e^{T\Lambda(\theta)}v_\theta$，便得（32.2）的首式。夹逼常数在零点都为一，故端点误差随倾斜减小，不随时间增长。

固定方向 $u$，暂把 $r_i,w_{ij},g_i,h_i,m$ 换成其 $u$ 投影，写 $K_s=K_{su}$。一次求导给 $Q v'_0+g=\Lambda'(0)\mathbf1$，左乘 $\pi$ 得 $\Lambda'(0)=m$，由 $\pi v'_0=0$ 得 $v'_0=h$。再求一次导并左乘 $\pi$，归一化消去右侧的 $2m\pi h$，得
$$
 \Lambda''(0)=
    \sum_{i,j}\pi_iq_{ij}w_{ij}^2+
    2\sum_i\pi_i r_i h_i+2\sum_{i,j}\pi_iq_{ij}w_{ij}h_j .
 \tag{32.3}
$$
这正是 $\sum_{i,j}\pi_iq_{ij}(w_{ij}+h_j-h_i)^2$。核对时用 $\pi Q(h^2)=0$，把平方势差和换成 $-2\sum_i\pi_i h_i(Qh)_i=2\sum_i\pi_i h_i(g_i-m)$；它与交叉项里的 $-2\sum_{i,j}\pi_iq_{ij}w_{ij}h_i$ 合并只余 $2\sum_i\pi_i r_i h_i$。各个方向都匹配，故 Hessian 就是上一章的 $\Sigma$。由局部解析性，三阶余项在足够小的实球上一致成立。

## 32.2 二次型给中间尺度的对数概率

设确定的 $\varepsilon_T>0$ 满足 $\varepsilon_T\to0$、$T\varepsilon_T^2\to\infty$。偏差变量和指数速度分别为
$$
 Z_T=\frac{A_T-Tm}{T\varepsilon_T},\qquad b_T=T\varepsilon_T^2.
$$
通常的平方根波动除以 $T\varepsilon_T$ 趋于零；我们问的是 $Z_T$ 还能以何种指数速度碰到一个远离零的区域。对半正定矩阵 $\Sigma$，记 $\Sigma^+$ 为其 Moore–Penrose 逆，即只在正特征值的方向取倒数，在核上置零。

**定理 32.2（有限链报酬的中等偏差）。** 从任何初态出发，$Z_T$ 满足速度 $b_T$ 的大偏差原理，其紧子水平速率函数为
$$
 I(x)=
 \begin{cases}
 \tfrac12x^{\mathsf T}\Sigma^+x,&x\in\operatorname{Ran}\Sigma,\\
 +\infty,&x\notin\operatorname{Ran}\Sigma .
 \end{cases}
 \tag{32.4}
$$
这里的大偏差原理仍是对开集给下界、闭集给上界，见[第二十九章](29_empirical_occupation_and_flow_large_deviations.md)。速度不是 $T$，而是 $b_T$。

**证明。** 令 $L_T(\theta)=b_T^{-1}\log E\exp(b_T\theta^{\mathsf T}Z_T)$。以 $\varepsilon_T\theta$ 代入（32.2）并扣均值，得对每个固定 $\theta$
$$
 L_T(\theta)\longrightarrow L(\theta)=\tfrac12\theta^{\mathsf T}\Sigma\theta .
 \tag{32.5}
$$
有限初态混合仍处在相同上下夹逼内。线性式 $\theta^{\mathsf T}x-L(\theta)$ 的上确界等于（32.4）：不在像空间时沿核放大符号合适的 $\theta$；在像空间时逐个正特征方向配方。像空间内二次型有界的区域为紧的椭球（若像空间为零，只有零点），故速率函数是良好的。

上界直接用指数 Markov。在一点要取得低于 $I$ 的指定指数成本，可先选一个 $\theta$ 使 $\theta^{\mathsf T}x-L(\theta)$ 超过该值，再缩小邻域使严格不等式仍成立。对紧集先选任意严格低于其速率下确界的数，再以相应邻域取有限覆盖，即得紧集上界。用 $\theta=\pm e_i$ 分别控制正负坐标尾，由（32.5），盒子外的概率指数可随盒宽任意增大。因此同一结论扩至闭集。

下界只须处理 $x\in\operatorname{Ran}\Sigma$，取 $\theta$ 使 $\Sigma\theta=x$。定义新律
$$
 \frac{dP_{\theta,T}}{dP}
       =\exp\{b_T[\theta^{\mathsf T}Z_T-L_T(\theta)]\}.
$$
在新律下，对每个坐标 $i$ 与固定实数 $s$，中心化变量 $Z_{T,i}-x_i$ 的缩放对数矩母函数趋于
$L(\theta+s e_i)-L(\theta)-s x_i=s^2\Sigma_{ii}/2$。以充分小的正负 $s$ 给任意固定偏差门槛各做一次 Markov 界，便知 $Z_T$ 在新律下依概率趋于 $x$。在包含于原开集的球 $B(x,\delta)$ 上，把原律写回新律，指数下界为 $L_T(\theta)-\theta^{\mathsf T}x-\delta\|\theta\|$，乘上新律下趋于一的球概率。令 $\delta\downarrow0$，得到 $-I(x)$ 的下界；遍历开集内有有限速率的 $x$ 即得所求。

## 32.3 真零方向不该拿一个小方差凑数

**推论 32.3（方向尾概率）。** 对任意 $z>0$，若 $u^{\mathsf T}\Sigma u>0$，则
$$
 \lim_{T\to\infty} b_T^{-1}\log P(u^{\mathsf T}Z_T\ge z)
       =-\frac{z^2}{2u^{\mathsf T}\Sigma u}.
 \tag{32.6}
$$
若 $u^{\mathsf T}\Sigma u=0$，对充分大的 $T$ 该事件不可能。

**证明。** 在像空间内写 $x=\Sigma^{1/2}y$ 且 $y$ 与核正交，$I(x)=\|y\|^2/2$。对条件 $u^{\mathsf T}x\ge z$ 使用 Cauchy–Schwarz，最小值由 $y$ 沿 $\Sigma^{1/2}u$ 取到，并且从严格半空间内可逼近。对闭半空间用上界、对严格半空间用下界，两者相合。零方差时，上一章命题 31.4 给原中心化投影是有界端点差，而 $T\varepsilon_T\to\infty$，故达不到 $z$。

**例题 32.4（跳数的偏差与净跳数的偏差）。** 取上一章等速两态链，记每次切换为一，小计总跳数，并另外记录从 $0$ 到 $1$ 的次数减反向次数。后一项就是终点与起点的状态数标之差，倾斜它不会影响长期中心化指数增长，速率函数只在该坐标为零时有限。前一项则有方差率 $\lambda$。选 $\varepsilon_T=T^{-1/4}$，总跳数超出 $\lambda T+xT^{3/4}$（$x>0$）的对数概率除以 $\sqrt T$ 趋于 $-x^2/(2\lambda)$；这不是带有精确乘性常数的尾概率等价式。

## 32.4 小结：同一张协方差在什么刻度上仍够用

一般跳权让倾斜进入非对角项，和只倾斜占用时间不同。靠近零点时中心化指数账的二阶项就是补偿鞅的协方差。只有在 $\sqrt T$ 与 $T$ 之间的指定尺度、且只问对数速度时，二阶项才给出本章的尾结论；零方向应回到端点判据，而不是使用一个近零的可逆矩阵。

## 习题

[查看本章题解](SOLUTIONS.md#第三十二章)

<div data-mb-exercise="ch32-ex01">

**练习 32.1。** 等速两态链，每次跳转记一。直接用 Poisson 跳数求 $\Lambda(s)$，给 $\varepsilon_T=T^{-1/3}$ 时 $L_T(\theta)$ 的二次极限，并计算第一个未消失的修正阶。

</div>

<div data-mb-exercise="ch32-ex02">

**练习 32.2。** 把原状态权重改为 $r_i+c$，跳权改为 $w_{ij}+\phi_j-\phi_i$。给出新倾斜矩阵与旧矩阵的相似关系，说明中心化后的局部谱与速率函数为何不变。

</div>

<div data-mb-exercise="ch32-ex03">

**练习 32.3。** 取 $\lambda=3$ 的例题 32.4。写出二维速率函数；求总跳数减 $3T$ 至少为 $2T^{3/4}$ 的对数概率极限，以及在同一尺度净跳数至少为 $T^{3/4}$ 的概率。

</div>

<div data-mb-exercise="ch32-ex04">

**练习 32.4。** 对等速跳数，比较固定平均偏差 $z>0$ 时的 Poisson 指数成本与 $z^2/(2\lambda)$。再解释为何 $\varepsilon_T=T^{-1/2}$ 时同一个证明不再给出中等偏差结论。

</div>

<div data-mb-exercise="ch32-ex05">

**练习 32.5。** 若 $u^{\mathsf T}\Sigma u>0$，在约束 $u^{\mathsf T}x=z$、$z>0$ 下求使（32.4）最小的唯一向量。若 $\Sigma=\operatorname{diag}(2,1,0)$、$u=(1,1,1)^{\mathsf T}$ 且 $z=3$，其余坐标怎样分摊偏差？

</div>

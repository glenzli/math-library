# 第六章　车停在两个格点之间，下一步怎样计价

按时间倒推以后，值函数仍然要在任意实数位置上读取。若只存储一张格点表，Euler 一步通常会落到两个格点之间。把这个结果简单舍入，可能让每一步的小位移都消失。用相邻格点的加权平均来读表，可以保留局部位移的信息，还能逐步控制每次插值给整段成本增加的误差。

## 6.1 从格点数据读出中间值

取状态维数 $d\geq1$、网格宽度 $\delta>0$，令 $G_\delta=\delta\mathbb Z^d$。对 $y\in\mathbb R^d$，每个坐标写作 $y_i=\delta(k_i+\theta_i)$，其中 $k_i=\lfloor y_i/\delta\rfloor\in\mathbb Z$、$0\leq\theta_i<1$。对每个 $\epsilon\in\{0,1\}^d$ 定义顶点与权重

$$
z_\epsilon=\delta(k+\epsilon),\qquad
w_\epsilon=\prod_{i=1}^d w_{\epsilon_i}(\theta_i),\qquad
w_0(\theta)=1-\theta,\quad w_1(\theta)=\theta .
$$

给定有界格点函数 $q:G_\delta\to\mathbb R$，令 $I_\delta q(y)=\sum_\epsilon w_\epsilon q(z_\epsilon)$。权重非负，且其和为 $\prod_i(1-\theta_i+\theta_i)=1$。在两个相邻立方体的公共面，公共面之外的顶点权重为零，两边都只读面上相同的顶点，故插值函数连续。在格点处只有该点的权重为 $1$。

**命题 6.1（插值的保序性、稳定性和一致误差）。** 若 $q\leq r$ 在 $G_\delta$ 上逐点成立，则 $I_\delta q\leq I_\delta r$。对任意有界格点函数 $q,r$，

$$
\|I_\delta q-I_\delta r\|_{\infty,\mathbb R^d}
\leq \|q-r\|_{\infty,G_\delta}.
$$

若 $\psi:\mathbb R^d\to\mathbb R$ 有界且为 $L$-Lipschitz，则

$$
\|I_\delta(\psi|_{G_\delta})-\psi\|_{\infty,\mathbb R^d}\leq L\sqrt d\,\delta .
$$

**证明。** 第一条逐项使用权重非负。第二条将每个顶点上的差用共同上界控制，再用权重和为 $1$。对第三条，$y$ 到立方体的任意顶点的欧氏距离至多 $\sqrt d\,\delta$，故每个顶点值距 $\psi(y)$ 至多 $L\sqrt d\,\delta$。将这些误差加权相加便得结论。

## 6.2 每一层的误差传到哪一层

沿用[第五章](05_time_discretization_and_euler_bellman.md)的时刻 $t_j$、时间步长 $h$、步数 $m$ 及非空紧动作集 $D\subseteq U$。在全空间格点上定义 $Q_m^D=g|_{G_\delta}$，并对 $j<m$、$z\in G_\delta$ 向后递推

$$
Q_j^D(z)=\min_{a\in D}
\left[h\,\ell(t_j,z,a)+I_\delta Q_{j+1}^D\bigl(z+h f(t_j,z,a)\bigr)\right].
$$

若 $D$ 有限，这一步能直接比较所有动作。一般紧 $D$ 下，被最小化的函数连续，仍有最小动作。归纳地，各层函数的绝对值至多 $M_g+(m-j)hM_\ell$，因为插值只用非负、总和为 $1$ 的权重。

**定理 6.2（状态离散误差和网格耦合）。** 设 $W_j^D$ 为第五章仅取时间网格的值函数，$C=e^{L_fT}(L_g+TL_\ell)$。则对每层有

$$
\begin{aligned}
\|Q_j^D-W_j^D|_{G_\delta}\|_{\infty,G_\delta}
&\leq (m-j)C\sqrt d\,\delta,\\
\|I_\delta Q_j^D-W_j^D\|_{\infty,\mathbb R^d}
&\leq (m-j+1)C\sqrt d\,\delta.
\end{aligned}
$$

若用第五章的有限动作网 $D_\eta$，令 $h\to0,\eta\to0,\delta/h\to0$，则 $I_\delta Q_0^{D_\eta}(x)$ 在每个紧初态集上一致趋于 $V(t,x)$。

**证明。** 固定格点 $z$ 和动作 $a$，记其 Euler 后继为 $y=z+h f(t_j,z,a)$。命题 6.1 和 $W_{j+1}^D$ 的统一 Lipschitz 界给

$$
\begin{aligned}
|I_\delta Q_{j+1}^D(y)-W_{j+1}^D(y)|
&\leq |I_\delta Q_{j+1}^D(y)-I_\delta(W_{j+1}^D|_{G_\delta})(y)|\\
&\quad+|I_\delta(W_{j+1}^D|_{G_\delta})(y)-W_{j+1}^D(y)|\\
&\leq \|Q_{j+1}^D-W_{j+1}^D|_{G_\delta}\|_{\infty,G_\delta}+C\sqrt d\,\delta.
\end{aligned}
$$

同一动作下的首步运行成本相同。对两个倒推式从两侧取最小值，得第 $j$ 层误差至多下一层误差加 $C\sqrt d\,\delta$。终层误差为零，由归纳得第一个结论。对任意初态再应用一次命题 6.1，得第二个结论。

对紧初态集 $K_0$，取含它的球，让 $\nu_f,\nu_\ell$ 为命题 5.6 对此球使用的动作连续模。将两个离散层的误差与第五章的收敛合起来，有

$$
\begin{aligned}
\sup_{x\in K_0}|I_\delta Q_0^{D_\eta}(x)-V(t,x)|
&\leq (m+1)C\sqrt d\,\delta
+\tau\bigl(\nu_\ell(\eta)+C\nu_f(\eta)\bigr)\\
&\quad+\sup_{x\in K_0}|W_0^U(x)-V(t,x)|.
\end{aligned}
$$

由于 $m=\tau/h$，第一项在给定耦合条件下趋零。第二项由动作连续模趋零，最后一项由定理 5.5 趋零。

## 6.3 有限计算所需的边界

上面的证明让格点分布在全空间。要在有限表里重现同样的结果，可只保留能影响给定初态集的格点层。设初态满足 $\|x\|_\infty\leq\bar R$，这里 $\|\cdot\|_\infty$ 是坐标最大范数。第 $0$ 层用于读取初值的插值顶点，都在坐标范围 $[-\bar R-\delta,\bar R+\delta]^d$ 中。第 $j$ 层取立方体

$$
[-R_j,R_j]^d,\qquad R_j=\bar R+\delta+j(M_f h+\delta).
$$

若某个格点 $z$ 在第 $j$ 层的立方体内，Euler 后继在每个坐标上相对 $z$ 最多移动 $hM_f$，而该后继所用的任一插值顶点又最多相对它移动 $\delta$。因此这些顶点全部在第 $j+1$ 层立方体内。对第 $m$ 层格点采样 $g$，再逐层倒推，就能在每个有限层上复现全空间表的对应值，因为计算中所需的格点都已包括。若改用更小的固定计算域，越界后如何读值要另行指定，上面的误差证明只用到了完整的插值顶点。

## 6.4 为什么不能每次都舍入

取一维模型 $x'=1$，从 $0$ 出发，$\ell=0$、$T=1$ 且 $g(z)=\min\{1,|z|\}$。令 $h=1/m$、$\delta=3h$。若每次用距离后继最近的格点代替它，则 $z+h$ 总会被舍回 $z$。从初态 $0$ 算到终点仍是 $0$，成本为 $0$，而真实成本为 $1$。

用同样的步长做线性插值，每一步在格点 $z$ 读到 $\tfrac23 Q_{j+1}(z)+\tfrac13Q_{j+1}(z+\delta)$。连续展开 $m$ 次，相当于对 $m$ 次独立选择取加权平均，每次以权重 $1/3$ 向右移一格。记向右的次数为 $B$，则 $B$ 服从二项分布，$Q_0(0)=\mathbb E\min\{1,\delta B\}$。均值和方差分别由 $m$ 次选择相加给出 $\mathbb E(\delta B)=1$ 与 $\mathbb E(\delta B-1)^2=2/m$。因此

$$
0\leq1-Q_0(0)=\mathbb E(1-\delta B)_+
\leq\mathbb E|\delta B-1|\leq\sqrt{2/m}.
$$

这个模型的插值值仍然收敛。定理 6.2 给的是只用全局 Lipschitz 界便能证明的步长条件，具体模型还可利用它自身的误差抵消。

## 习题

<div data-mb-exercise="det-opt-06-01">

**6.1** 证明多线性插值在每个立方体上精确重现仿射函数。具体而言，若格点数据在该立方体的顶点上等于 $\psi(z)=b\cdot z+c$，则对立方体内每个 $y$ 有 $I_\delta q(y)=\psi(y)$。

</div>

<div data-mb-exercise="det-opt-06-02">

**6.2** 取一维模型、一个长度为 $1$ 的时间步、初始格点 $z=0$ 及 $\delta=1$。令 $x'=a$、$U=[0,1]$、$\ell=0$、$g(y)=\min\{1,|y-1/3|\}$。比较只用时间网格的最优成本和引入格点插值后的最优成本，并分别给出一个最优动作。

</div>

<div data-mb-exercise="det-opt-06-03">

**6.3** 两张状态网格表使用相同的动力学、时间网格、状态网格及动作集。设终层表的最大范数距离不超过 $b$，第 $j$ 层每单位时间运行成本的差对所有格点与动作不超过 $e_j$。证明第 $0$ 层表的最大范数距离不超过 $b+h\sum_{j=0}^{m-1}e_j$。

</div>

<div data-mb-exercise="det-opt-06-04">

**6.4** 令 $\psi:\mathbb R^d\to\mathbb R$ 为有界 $C^2$ 函数，且 Hessian 的算子范数处处不超过 $M$。证明

$$
\|I_\delta(\psi|_{G_\delta})-\psi\|_{\infty,\mathbb R^d}\leq \frac{Md\delta^2}{8}.
$$

若定理 6.2 中所有 $W_j^D$ 都另行满足这个 Hessian 界，将它代入状态误差估计会得到什么新的步长项？

</div>

<div data-mb-exercise="det-opt-06-05">

**6.5** 在一维问题中，若从初态格点 $0$ 开始，取 $x'=a$、$D=\{-1,1\}$、$h=\delta/2$，问为了对两种动作都倒推，在第 $j$ 层必须保留哪些能以非零插值权重参与计算的格点？证明这个初态的确切依赖集，并求每层的格点数。

</div>

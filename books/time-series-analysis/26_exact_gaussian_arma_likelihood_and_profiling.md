# 第二十六章　把整段高斯 ARMA 读数写成精确似然

只有一段短记录时，模型说的“昨天还有一个扰动”并不会因为记录从今天开始，就自动变成零。若把开头之前的扰动设成零，得到的分数可能方便，却不再是平稳模型对这段读数给出的联合密度。本章保留开头的不确定性：先用自回归差分把大部分协方差移到对角线旁，再用有限创新分解逐条取出真正的预测误差。这也使均值和方差尺度能够直接消去，而无需在搜索时把它们与相关参数一起逐一试探。

## 26.1　差分把密集矩阵变成带状

固定非负整数 $p,q$。连续时点 $1,\ldots,n$ 的读数为 $X_t=\mu+U_t$，其中 $U$ 是平稳因果高斯 ARMA：
$$
\phi(B)U_t=\vartheta(B)\epsilon_t,\qquad
\phi(z)=1-\sum_{j=1}^p \varphi_j z^j,\quad
\vartheta(z)=\sum_{j=0}^q\theta_j z^j,\quad\theta_0=1.
\tag{26.1}
$$
$B$ 表示滞后一期。假定 $\phi$ 在闭单位圆盘无零点，$\epsilon_t$ 对全体整数时点独立同分布于 $N(0,v)$，$v>0$。这里不要求 $\vartheta$ 严格可逆。因 $\vartheta/\phi$ 在某半径大于一的圆盘解析，其幂级数系数按某个几何速率衰减，故可取绝对可和的因果表示 $U_t=\sum_{j\ge0}\psi_j\epsilon_{t-j}$，其中 $\psi_0=1$。开头以前的 $\epsilon$ 也参加生成。

**定义 26.1（保留开头的有限差分）。** 令 $F$ 是单位下三角阵，使
$$
Y_t=(FU)_t=U_t-\sum_{j=1}^{\min(p,t-1)}\varphi_j U_{t-j}
\quad(1\le t\le n).
\tag{26.2}
$$
$F$ 只在手头的有限向量上作用。这不是断言活在记录外的 $U_{t-j}$ 等于零；其影响留在 $Y_1,\ldots,Y_p$ 的协方差里。

**定理 26.2（精确带宽）。** $G_Y=\operatorname{Cov}(Y_{1:n})$ 正定，带宽至多 $b=\max(0,p-1,q)$。对 $t,s>p$，
$$
(G_Y)_{ts}=
\begin{cases}
v\sum_{j=0}^{q-h}\theta_j\theta_{j+h},&h=|t-s|\le q,\\
0,&h>q.
\end{cases}
\tag{26.3}
$$
开头涉及的其余带内条目仍按真实平稳协方差计算。具体地，记 $f_{t0}=1$，$f_{tj}=-\varphi_j$ 对 $1\le j\le\min(p,t-1)$；若 $\gamma(k)=\operatorname{Cov}(U_t,U_{t-k})$，则
$$
(G_Y)_{ts}=\sum_{j=0}^{\min(p,t-1)}
\sum_{k=0}^{\min(p,s-1)} f_{tj}f_{sk}\gamma(t-s-j+k).
\tag{26.4}
$$
有了协方差带，用[上一章](25_finite_innovations_and_banded_covariance.md)的递推算因子需 $O(n(b+1)^2)$ 次四则运算；这个计数不包括求模型所需的平稳协方差。

**证明。** 当 $t>p$，(26.2) 就是完整的自回归差分，因此 $Y_t=\sum_{j=0}^q\theta_j\epsilon_{t-j}$，给出 (26.3)。若 $t>s$ 且 $t-s>b$，不可能有 $t\le p$，因为那时 $t-s\le p-1$。因此 $Y_t$ 所用的最早扰动时点是 $t-q>s$，而无论 $s$ 是否超过 $p$，因果性都使 $Y_s$ 仅用截至 $s$ 的扰动，故二者协方差为零。展开两个有限差分即得 (26.4)。任意非零线性组合 $\sum_t g_t U_t$ 的最后非零系数所在时点 $t_*$，给了 $\epsilon_{t_*}$ 一个不能由较早变量抵消的系数 $g_{t_*}$。因此方差至少为 $g_{t_*}^2v>0$，$G_U$ 正定。$F$ 可逆，故 $G_Y$ 正定，带状复杂度由上一章命题 25.3 给出。

## 26.2　正态创新给出整段密度，而不只是残差平方和

**定理 26.3（精确似然与尺度剖面）。** 暂定 $\phi,\vartheta$；令 $G_Y/v=L\operatorname{diag}(w_1,\ldots,w_n)L^{\mathsf T}$，$L$ 为单位下三角，$w_i>0$。对观测向量 $x=(x_1,\ldots,x_n)^{\mathsf T}$，记
$$
r=L^{-1}Fx,\qquad d=L^{-1}F\mathbf 1,\qquad
S(\mu)=\sum_{i=1}^n\frac{(r_i-\mu d_i)^2}{w_i}.
$$
则整段高斯对数似然为
$$
\ell(\mu,v)=-\tfrac12
\left(n\log(2\pi)+n\log v+\sum_{i=1}^n\log w_i+S(\mu)/v\right).
\tag{26.5}
$$
若均值未知且读数不全相同，固定 $\phi,\vartheta$ 后的唯一极大点是
$$
\widehat\mu=\frac{\sum_i d_i r_i/w_i}{\sum_i d_i^2/w_i},
\qquad
\widehat v=S(\widehat\mu)/n .
\tag{26.6}
$$
若均值已知且 $S(\mu)>0$，则只需用 $\widehat v=S(\mu)/n$。对应该模型的相关参数仍要比较 $n\log(\widehat v)+\sum_i\log w_i$，一般不能仅比较残差平方和。

**证明。** 对给定参数，$e=L^{-1}F(X-\mu\mathbf1)$ 是均值为零、各坐标独立的高斯向量，方差分别为 $v w_i$。$L^{-1}F$ 的行列式为一，所以从 $e$ 的乘积密度换回 $X$ 时没有额外因子。若用标准化创新 $e_i/\sqrt{v w_i}$，方差会化为一，但换元时就必须保留 $\prod_i(vw_i)^{-1/2}$。两种写法都给 (26.5)。因 $F,L$ 可逆，$d\ne 0$，$S$ 为曲率严格正的二次式；配方给出 $\widehat\mu$，且除非 $x$ 是常数列，否则最小值为正。再对 $v>0$ 最小化 $n\log v+S/v$，其导数为 $(nv-S)/v^2$，唯一极小点是 $S/n$；代回以后 $S/\widehat v=n$ 是共同常数。若最小 $S$ 为零，则在允许的开区间 $v>0$ 内没有有限极大点，令 $v\downarrow0$ 可使似然无界。这包括均值未知而只有一条读数的情形。

## 26.3　第一条预测是空的，不应是确定的

**例题 26.4（同一 AR(1)，两种目标函数）。** 若 $p=1,q=0$，$|\varphi_1|<1$，则 $Y_1=U_1$ 的方差为 $v/(1-\varphi_1^2)$，其后的 $Y_t=\epsilon_t$ 与 $Y_1$ 及彼此独立。于是 $L=I$，$w_1=(1-\varphi_1^2)^{-1}$，其余 $w_i=1$。式 (26.5) 同时计入第一条的加权平方与 $\log w_1$。也可以明确作另一个问题：只比较给定 $X_1$ 的 $X_2,\ldots,X_n$ 条件密度。后一问题恰好去掉第一条的密度项，并不是数值计算中把同一个密度算得更粗。

移动平均的开头更容易误处理。例如 MA(1) 的第一条为 $\epsilon_1+\theta_1\epsilon_0$，方差是 $v(1+\theta_1^2)$；平稳模型没有把 $\epsilon_0$ 当成已知。如果假定 $\epsilon_0=0$ 再递推并用各步同方差评分，换的是初始模型，连第一条的边际分布都不同。在联合高斯且针对同一批时点时，协方差完全相同的两套 MA(1) 参数给出完全相同的**精确**密度；[第四章](04_ma1_invertibility_covariance.md)的倒数配方不是可用边界初始化把它们“区分开”的现象。

## 习题

[查看本章题解](SOLUTIONS.md#第二十六章)

<div data-mb-exercise="ch26-ex01">

**练习 26.1（两条 MA(1) 记录）。** 对均值零的平稳高斯 MA(1)，取 $\theta_1=1/2$，观测 $x=(2,1)$，尺度 $v>0$ 未知。求两条标准尺度创新方差、创新、$S(0)$、$\prod_i w_i$ 与 $\widehat v$；和假定 $\epsilon_0=0$ 时的平方和比较。

</div>

<div data-mb-exercise="ch26-ex02">

**练习 26.2（未知均值不取普通平均）。** 对平稳高斯 AR(1)，固定 $\varphi_1=1/2$，观测 $x=(0,2,1)$。求 (26.6) 的两项估计，说明哪一个开头权重会在给定第一条的条件似然里消失。

</div>

<div data-mb-exercise="ch26-ex03">

**练习 26.3（ARMA(2,1) 的差分边界）。** 设 $\phi(z)=1-\varphi_1 z-\varphi_2z^2$、$\vartheta(z)=1+\theta z$，满足 (26.1) 的条件。写出 $Y_1,\ldots,Y_4$；计算 $\operatorname{Cov}(Y_1,Y_2),\operatorname{Cov}(Y_1,Y_3),\operatorname{Cov}(Y_2,Y_3)$，用 $\gamma$ 或 $v,\theta$ 表示。为什么不能把 $Y_2$ 直接当作纯移动平均？

</div>

<div data-mb-exercise="ch26-ex04">

**练习 26.4（算法不能替模型制造辨识）。** 比较零均值正态 MA(1) 的 $(\theta_1,v)=(2,1),(1/2,4)$。证明两者在任意有限观测时点上给相同精确密度；若对两组都以 $\epsilon_0=0$ 启动，第一条的密度在 $x_1=0$ 是否相同？

</div>

<div data-mb-exercise="ch26-ex05">

**练习 26.5（跨过空档时，差分不能按表格行数算）。** 对平稳高斯 AR(1)，$|\varphi_1|<1$，均值 $\mu$、驱动方差 $v$ 已知。只观测确定时点 $t_1<t_2$。写出第二条给定第一条的均值与方差，以及这两条读数的协方差行列式；说明将它们作为相邻时点计算似然会错在哪里。

</div>

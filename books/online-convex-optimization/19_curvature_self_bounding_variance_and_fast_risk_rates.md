# 第十九章　风险本身有曲率时，随机误差为什么能随偏差一起缩小

上一章将累积后悔变成总体风险时，付出了一项平方根量级的随机偏差界。这个界把每轮的损失差值看成同样不确定，哪怕当前点早已接近总体最优点，也给相同的最坏波动预算。如果总体风险有统一的强凸性，而且每条样本损失随参数的变化不太剧烈，那么波动的条件方差就能由当轮风险差控制；这是取得更快高概率风险界的关键。

## 19.1 从强凸风险到局部方差界

沿用第十八章的独立样本与过去可测的输出。这里不要求样本损失的值落在 $[0,1]$，改为假设 $C$ 凸且直径至多 $D>0$，每条损失在 $C$ 上为 $G$-Lipschitz（$G>0$），即
$$
 |f(w,z)-f(u,z)|\le G\|w-u\| .
$$
假设总体风险 $F(w)=\mathbb E f(w,Z)$ 处处有限，并有固定的最优点 $u\in C$。要求 $F$ 为 $\lambda$-强凸，$\lambda>0$，含义是对 $w,v\in C$ 和 $t\in[0,1]$，
$$
 F((1-t)v+tw)\le(1-t)F(v)+tF(w)-\tfrac\lambda2t(1-t)\|w-v\|^2.
$$
因此下面只依赖总体风险的曲率，不先要求每个样本损失都强凸。

**引理 19.1（风险差控制方差）。** 令 $\Delta_t=F(w_t)-F(u)\ge0$，$g_t=f(w_t,Z_t)-f(u,Z_t)$，$Y_t=\Delta_t-g_t$。则
$$
 \|w_t-u\|^2\le\frac{2\Delta_t}{\lambda},\qquad
 \mathbb E[Y_t^2\mid\mathcal F_{t-1}]
   \le \frac{2G^2}{\lambda}\Delta_t,
 \qquad |Y_t|\le 2GD .
 \tag{19.1}
$$

**证明。** 对任意 $w\in C$，由最优性 $F(u)\le F((1-t)u+tw)$。与强凸式合并，除以 $t>0$，再令 $t\downarrow0$，得到 $F(w)-F(u)\ge\lambda\|w-u\|^2/2$。该证明即使 $u$ 位于边界也成立，无需假定其梯度为零。

因 $w_t$ 对过去可测，$\mathbb E[g_t\mid\mathcal F_{t-1}]=\Delta_t$，于是 $Y_t$ 是条件均值为零的鞅差。其条件二阶矩是 $g_t$ 的条件方差，不大于 $g_t$ 的条件二阶矩。由 Lipschitz 条件 $|g_t|\le G\|w_t-u\|$，故二阶矩至多为 $G^2\|w_t-u\|^2\le2G^2\Delta_t/\lambda$。最后 $|g_t|\le GD$，其条件期望绝对值也至多 $GD$，所以 $|Y_t|\le2GD$。

## 19.2 吸收随机项，获得快速度界

**定理 19.2（自控制方差下的风险转化）。** 在上节条件下，取确定正数
$$
 \theta=\min\left\{\frac1{2GD},\frac{\lambda}{4G^2}\right\}.
$$
则对任意 $0<\eta<1$，以至少 $1-\eta$ 的概率，有
$$
 F(\bar w_T)-F(u)
 \le \frac{2R_T(u)}T+\frac{2\log(1/\eta)}{\theta T}.
 \tag{19.2}
$$

**证明。** 对 $|s|\le1$，有 $\exp(s)\le1+s+s^2$。例如展开指数级数，二阶及以上项之和的绝对值至多为 $s^2\sum_{k=2}^{\infty}1/k!<s^2$，即可证得。由 $\theta|Y_t|\le1$、零条件均值和 (19.1)，
$$
 \begin{aligned}
 \mathbb E[\exp(\theta Y_t)\mid\mathcal F_{t-1}]
 &\le1+\theta^2\mathbb E[Y_t^2\mid\mathcal F_{t-1}]\\
 &\le \exp(2\theta^2G^2\Delta_t/\lambda)\\
 &\le \exp(\theta\Delta_t/2).
 \end{aligned}
$$
$\Delta_t$ 对过去可测，所以反复条件化得到
$$
 \mathbb E\exp\left(\theta\sum_{t=1}^T Y_t
                       -\tfrac\theta2\sum_{t=1}^T\Delta_t\right)\le1 .
$$
由 Markov 不等式，以至少 $1-\eta$ 的概率，
$$
 \sum_{t=1}^T Y_t\le\tfrac12\sum_{t=1}^T\Delta_t+\frac{\log(1/\eta)}\theta.
$$
而 $\sum_t\Delta_t=R_T(u)+\sum_tY_t$，将右侧一半的累积风险差移至左侧，得到
$$
 \sum_t\Delta_t\le2R_T(u)+\frac{2\log(1/\eta)}\theta.
$$
对平均点用 $F$ 的凸性，并除以 $T$，即得结论。这里不对随机的 $\sum\Delta_t$ 先取某个确定上界，而是直接让它抵消同一记录中一部分累积随机项。

## 19.3 与逐轮强凸后悔界接合

如果算法还给出对同一个固定 $u$ 的确定上界 $R_T(u)\le r_T$，且 $r_T$ 只有对数级增长，那么 (19.2) 就是 $(\log T+\log(1/\eta))/T$ 级的高概率风险界。命题和定理都未从总体风险强凸直接推出这一在线后悔上界；还需要选择能在所给逐轮损失上取得该界的方法。一个常用充分条件是第三章的闭凸可行集、可微延拓的逐轮 $\lambda$-强凸损失及有界梯度，采用对应的投影步长，获得 $r_T\le G^2(1+\log T)/(2\lambda)$。结合两条证书得到
$$
 F(\bar w_T)-F(u)\le
    \frac{G^2(1+\log T)}{\lambda T}
    +\frac{2\log(1/\eta)}{\theta T}.
$$
这样把算法的确定性后悔控制和统计意义下的风险控制分开：改变采样假设时，在线后悔证书可能仍成立，但风险转化的条件未必继续成立。

## 19.4 习题

<div data-mb-exercise="ch19-ex01">

**19.1** 在 $C=[1,2]$ 上取风险 $F(w)=w^2/2$。求最优点并直接证明 $F(w)-F(u)\ge(w-u)^2/2$，说明为什么该证明不需要最优点梯度为零。

</div>

<div data-mb-exercise="ch19-ex02">

**19.2** 取 $C=[-1,1]$、$Z\in[-1,1]$，损失为 $f(w,Z)=(w-Z)^2/2$。验证可用 $G=2,D=2,\lambda=1$；计算 $u$、$F(w)-F(u)$ 与定理19.2 中的 $\theta$，并写出相应高概率界。

</div>

<div data-mb-exercise="ch19-ex03">

**19.3** 在习题 19.2 中，若使用第三章的逐轮强凸后悔上界 $R_T(u)\le2(1+\log T)$，将其与 (19.2) 合并，得到明确的高概率风险上界。比较在固定失败概率时该界与第十八章平方根项的阶数。

</div>

<div data-mb-exercise="ch19-ex04">

**19.4** 在习题 19.2 中进一步令 $Z=\pm1$ 等概率。固定 $w$，算出相对最优点的样本损失差、其方差与总体风险差；对照引理 19.1 的常数，判断哪一步用了较粗的界。

</div>

<div data-mb-exercise="ch19-ex05">

**19.5** 若只要求总体风险凸和样本损失 Lipschitz，并不要求强凸，考虑 $f(w,Z)=(1+wZ)/2$、$w\in[-1,1]$、$Z=\pm1$ 等概率。取最优点 $u=0$，证明不存在有限常数 $C_0$，使所有 $w$ 都满足 $\operatorname{Var}(f(w,Z)-f(u,Z))\le C_0(F(w)-F(u))$。

</div>

[查看习题解答](SOLUTIONS.md#第十九章)

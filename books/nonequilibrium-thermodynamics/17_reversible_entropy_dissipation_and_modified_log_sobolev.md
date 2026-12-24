# 第十七章　可逆跃迁链的相对熵怎样得到定量下降率

第五章已经用转移流量表示有限 Markov 链的熵产生，并指出在详细平衡下相对熵随时间不增。但是单调下降并没有给出还需多久才能接近平衡；同样的相对熵初值可能对应速度不同的过程。本章把相对熵的导数精确写成一个离散 Dirichlet 形式，再通过修正对数 Sobolev 不等式将这个瞬时下降量与当前相对熵联系起来，并比较它和线性谱隙的关系。

## 17.1 可逆链的密度也沿同一个半群演化

取有限状态集 $E$，至少有两个状态。对 $x\ne y$，设 $q(x,y)\ge0$ 为连续时间跃迁率，生成元作用于实函数：
$$
 Lg(x)=\sum_{y\ne x}q(x,y)(g(y)-g(x)).
$$
假定链不可约，且存在严格正概率分布 $\pi$ 满足详细平衡 $\pi(x)q(x,y)=\pi(y)q(y,x)$。令 $P_t=e^{tL}$ 为转移半群，$\langle f,g\rangle_\pi=\sum_x\pi(x)f(x)g(x)$。定义双线性 Dirichlet 形式
$$
 \mathcal E(f,g)=\tfrac12\sum_{x,y}\pi(x)q(x,y)
               (f(y)-f(x))(g(y)-g(x)).
 \tag{17.1}
$$
双求和中的对角项约定为零。详细平衡允许互换 $x,y$，把各项合并即得到 $\mathcal E(f,g)=-\langle f,Lg\rangle_\pi$。因此 $L$ 在该内积下自伴，且 $-L$ 半正定。常函数属于其核；若 $\mathcal E(f,f)=0$，所有正率边上的 $f$ 差值均为零，图连通（由不可约性及详细平衡保证），所以 $f$ 必为常函数。

对一份概率分布 $\mu$，记其相对于 $\pi$ 的密度为 $f(x)=\mu(x)/\pi(x)$，则 $f\ge0$、$\langle f,1\rangle_\pi=1$。如果分布按 Markov 跃迁演化，则密度满足 $f_t=P_tf_0$：因为 $\sum_y\mu_t(y)g(y)=\sum_x\mu_0(x)P_tg(x)=\langle P_tf_0,g\rangle_\pi$，这里用到了半群自伴性。质量保持且所有 $f_t$ 非负。

还需知道任何初始密度在正时间严格为正。取常数 $c>\max_x\sum_{y\ne x}q(x,y)$，令 $K=I+L/c$，是非负行随机矩阵。则
$$
 P_t=e^{-ct}\sum_{m=0}^\infty\frac{(ct)^m}{m!}K^m.
$$
不可约性使任意两状态间有某条正率路径，因此相应某个 $K^m$ 元素为正。在 $t>0$，上式每个系数严格正，所以 $P_t$ 的全部元素正，从而非零概率密度演化后严格正。

## 17.2 相对熵的导数是关于密度及其对数的 Dirichlet 形式

使用自然对数，定义概率密度的相对熵
$$
 H(f)=\sum_{x\in E}\pi(x)f(x)\log f(x)
$$
（零值用连续延拓 $0\log0=0$）。由 $s\log s$ 严格凸及密度归一，$H(f)\ge0$，且等号仅对常密度一成立。

**定理 17.1（熵耗散恒等式）。** 若初始密度严格正，则所有 $t\ge0$（零处为右导数）满足
$$
 \frac{d}{dt}H(f_t)=-\mathcal E(f_t,\log f_t).
 \tag{17.2}
$$
非负初态也在 $t>0$ 满足此式。右侧非正，且在严格正密度处仅当 $f_t=1$ 才为零。

**证明。** 对有限和逐项微分，质量保持使 $\sum_x\pi(x)\dot f_t(x)=0$，因此
$$
 \frac{d}{dt}H(f_t)=\langle\log f_t,Lf_t\rangle_\pi
                  =-\mathcal E(f_t,\log f_t).
$$
最后使用 (17.1) 及其对称性。对任意正实数 $a,b$，有 $(a-b)(\log a-\log b)\ge0$，等号仅当 $a=b$。每个正率边的贡献都是这一形式乘非负权，所以耗散非负且等号迫使所有正率边两端密度相同，连通后密度只能为一。非负初态在任何正时间转为严格正，故同一证明成立。此处的耗散量是可逆链的相对熵导数；第五、六章非可逆稳态的环流熵产生不能直接用这个零态结论替代。

## 17.3 修正对数 Sobolev 常数控制全部初始概率的衰减

定义最优常数
$$
 \alpha_*=\inf_{\substack{f>0,\ \langle f,1\rangle_\pi=1\\f\ne1}}
             \frac{\mathcal E(f,\log f)}{H(f)}.
 \tag{17.3}
$$
这给出修正对数 Sobolev 不等式在本书时间规范下的常数：$H(f)\le\alpha_*^{-1}\mathcal E(f,\log f)$。它与常见以 $g^2$ 为密度且右边只用 $\mathcal E(g,g)$ 的 Gross 型对数 Sobolev 不等式不是同一常数。相关离散理论可参看 [Bobkov–Tetali 的原文](https://doi.org/10.1007/s10959-006-0016-3)。

**定理 17.2（熵指数界与瞬时不等式的等价）。** 对任意给定 $\alpha>0$，下列两条等价：
- 对所有严格正概率密度有 $\mathcal E(f,\log f)\ge\alpha H(f)$。
- 对所有概率密度（允许零值）及所有 $t\ge0$，有 $H(P_tf)\le e^{-\alpha t}H(f)$。

**证明。** 第一条结合 (17.2) 给 $\dot H(f_t)\le-\alpha H(f_t)$。严格正初态从零时积分，立得指数界；非负初态可从任意 $s>0$ 开始积分到 $t>s$，得到 $H(f_t)\le e^{-\alpha(t-s)}H(f_s)$，再令 $s\downarrow0$。有限状态下 $P_sf\to f$，而 $s\log s$ 在零处连续，因此也得到同样结论。反向若指数界对所有初态成立，取任一严格正密度，从零处取右导：
$$
 \left.\frac{d}{dt}H(P_tf)\right|_{t=0+}
     \le-\alpha H(f).
$$
由 (17.2) 即得第一条。因此最佳瞬时耗散比与统一指数衰减率在常数上恰一致，不必用某个中间时间的拟合值代替它。

## 17.4 从线性谱隙得到保守下界，并用小扰动得到上界

记 $\operatorname{Var}_\pi(g)=\sum_x\pi(x)(g(x)-\sum_y\pi(y)g(y))^2$。正定谱隙定义为
$$
 \lambda=\inf_{\operatorname{Var}_\pi(g)>0}
                       \frac{\mathcal E(g,g)}{\operatorname{Var}_\pi(g)}.
$$
由上一节 $-L$ 对称且只有常函数的零核，其正特征值的最小值为 $\lambda>0$。设 $\pi_{\min}=\min_x \pi(x)>0$。

**定理 17.3（谱隙的双向比较）。** 在上述假设下，
$$
 \pi_{\min}\lambda\ \le\ \alpha_*\ \le\ 2\lambda .
 \tag{17.4}
$$

**证明。** 对任一严格正归一密度，每个 $f(x)\le1/\pi(x)\le1/\pi_{\min}$。故对这些取值之间的任意正数 $a,b$，积分中值给 $(a-b)(\log a-\log b)\ge\pi_{\min}(a-b)^2$，因为区间上的对数导数 $1/s\ge\pi_{\min}$。逐边应用得
$$
 \mathcal E(f,\log f)\ge\pi_{\min}\mathcal E(f,f)
 \ge\pi_{\min}\lambda\operatorname{Var}_\pi(f).
$$
而 $\log s\le s-1$，所以 $H(f)\le\sum_x\pi(x)f(x)(f(x)-1)=\operatorname{Var}_\pi(f)$。由此得到下界及 $\alpha_*>0$。

反向取一个均值零的实特征函数 $g$，满足 $-Lg=\lambda g$、$\|g\|_{L^2(\pi)}>0$。在有限状态上 $g$ 有界，对充分小的非零实数 $\varepsilon$，$f_\varepsilon=1+\varepsilon g$ 是严格正归一密度。用 Taylor 公式逐状态展开，得到
$$
 H(f_\varepsilon)=\tfrac12\varepsilon^2\operatorname{Var}_\pi(g)
                       +O(\varepsilon^3),\qquad
 \mathcal E(f_\varepsilon,\log f_\varepsilon)
      =\varepsilon^2\mathcal E(g,g)+O(\varepsilon^3).
$$
第一式的线性项由均值零消失；第二式用 $\mathcal E(1,h)=0$ 及 $\log(1+\varepsilon g)=\varepsilon g+O(\varepsilon^2)$。取两者比值并令 $\varepsilon\to0$，得极限 $2\lambda$，而 (17.3) 的下确界不能大于这组比值的极限。因此 $\alpha_*\le2\lambda$。这一比较说明靠近平衡的二阶熵曲率给出上限，不足以单独证明任意初态均按这个上限衰减。下一章将看到某些对称小系统可以达到上限，并能通过张量化精确推到独立乘积系统。

## 习题

<div data-mb-exercise="ch17-ex01">

二状态链的跳率 $q(0,1)=2,q(1,0)=3$。求 $\pi$、谱隙及 (17.4) 提供的 $\alpha_*$ 区间，再写出一个相对熵的统一指数上界。

</div>

<div data-mb-exercise="ch17-ex02">

设有限概率 $\pi$ 严格正，直接验证重置生成元 $Lg=c(\sum_y\pi(y)g(y)-g)$（$c>0$）满足详细平衡。证明 $P_tf=1+e^{-ct}(f-1)$ 对任意概率密度成立，并由凸性获得熵指数界。

</div>

<div data-mb-exercise="ch17-ex03">

对三个状态的均匀 $\pi$，相邻状态 $0\leftrightarrow1\leftrightarrow2$ 的双向跳率均为一，其余率零。求 $-L$ 的全部特征值，给出 (17.4) 的常数区间，并构造达到 $2\lambda$ 比值极限的小扰动密度。

</div>

<div data-mb-exercise="ch17-ex04">

取任意两个严格正的概率密度 $f,g$（归一于同一严格正 $\pi$）。证明沿线性混合 $f_s=(1-s)f+sg$ 的熵是凸函数，并给出严格性条件；据此说明重置链的熵界为何对允许零值的初态也成立。

</div>

<div data-mb-exercise="ch17-ex05">

证明若把全部跃迁率同时乘以 $b>0$，则新的谱隙和 $\alpha_*$ 都乘以 $b$，且分布随时间的变化等价于原链的 $bt$ 时刻。解释这为何要求报告具体的时间规范。

</div>

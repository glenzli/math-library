# 第九章　垫片上的热流、谱计数与热迹

第八章已经把任意平方可积分布拆成一串 Dirichlet 特征形状。让每种形状按自己的速率衰减，就得到一套在垫片上流动的热演化。可这仍没告诉我们“有多少种形状”，特别是频率越来越高时的密度。垫片的自相似性给出一个简单办法：临时把每个小胞元的角点接地，比较这一额外约束前后的谱。三倍的胞元数和五倍的特征值尺度，一起定出谱计数和热迹的幂次；不必先求完整的特征值表。

## 9.1　从谱展开到热方程

沿用第八章的 $H,\mathcal F_0,(\lambda_j,\phi_j)$。对 $f\in H$，定义
$$
P_tf=\sum_{j\ge1}e^{-t\lambda_j}\langle f,\phi_j\rangle_2\phi_j
\qquad(t\ge0).
\tag{9.1}
$$
$P_0$ 是恒等，且 $P_{t+s}=P_tP_s$；每个因子不超过 $1$，所以 $\|P_t\|_{H\to H}\le1$。支配收敛给 $P_tf\to f$ 在 $t\downarrow0$ 的 $L^2$ 极限。对正 $t$，$\sup_{\lambda\ge0}\lambda e^{-2t\lambda}<\infty$，故 $P_tf\in\mathcal F_0$。在 $t$ 远离零的小区间内，$\lambda e^{-t\lambda}$ 也一致有界，所以按系数微分给 $H$ 中的导数，并由定理 8.2 得到
$$
\left\langle \frac{d}{dt}P_tf,v\right\rangle_2=-E(P_tf,v)
\quad (v\in\mathcal F_0,\ t>0).
\tag{9.2}
$$
这是热方程的弱含义。其中正定的 Dirichlet 特征值 $\lambda_j$ 对应衰减的指数；如果用 $e^{+t\lambda_j}$，不仅热流方向相反，一般初值在 $L^2$ 中也没有输出。

**命题 9.1（保正与温度上界）。** 若 $0\le f\le1$ 几乎处处，则 $0\le P_tf\le1$ 几乎处处；对 $t>0$ 可取连续代表逐点成立。

**证明。** 对步长 $h>0$，以谱乘子 $(1+h\lambda_j)^{-1}$ 定义 $u=R_h f$，则 $u\in\mathcal F_0$ 且 $\langle u-f,v\rangle_2+hE(u,v)=0$ 对所有 $v\in\mathcal F_0$ 成立。取 $v=u^-$，第七章的截断不等式给 $E(u,u^-)\le-E(u^-)$，内积项不超过 $-\|u^-\|_2^2$，所以 $u\ge0$。再取 $v=(u-1)_+$；截断保留零边值并有有限能量，且按每层逐边比较，$E(u,v)\ge E(v)$。理由是 $v$ 关于 $u$ 单调且为 $1$-Lipschitz，故任意一对边值的差乘以截断差，至少为截断差的平方。又 $\langle u-f,v\rangle_2\ge\|v\|_2^2$，所以 $v=0$。因此 $R_h$ 保持区间 $[0,1]$。

固定 $t>0$，谱上 $(R_{t/n})^n$ 的乘子 $(1+t\lambda_j/n)^{-n}$ 趋于 $e^{-t\lambda_j}$ 且被 $1$ 控制，所以迭代在 $H$ 中趋于 $P_t f$。$[0,1]$ 值函数的集合在 $L^2$ 中闭（正部和负部均为 $1$-Lipschitz 的截断），因此极限仍有界。由连续代表和 $\mu$ 的全支撑，界改为逐点也成立。它并不要求 $P_t1=1$，因为外角是零温边界。

## 9.2　增加胞元边界，正好数出一份较窄的谱

定义 $N(\Lambda)=\#\{j:\lambda_j\le\Lambda\}$，按重数计。对 $m\ge0$，在 $\mathcal F_0$ 中额外要求 $u|_{V_m}=0$，所得子空间记为 $\mathcal F_m^0$。从任意一个 $m$ 级胞元拉回整块垫片，该胞元内的函数可以独立选成一份 $\mathcal F_0$ 的函数。反过来，把 $3^m$ 份这样的函数分别放进各胞元，在公共角全为零，因此得到一个连续且属于 $\mathcal F_m^0$ 的函数。

**命题 9.2（受约束谱的缩放）。** $\mathcal F_m^0$ 的弱谱是 $3^m$ 份相同的 $5^m\lambda_1,5^m\lambda_2,\ldots$。其在 $\Lambda$ 下的计数为 $3^mN(\Lambda/5^m)$。

**证明。** 对放进胞元 $K_w$ 的拉回函数 $u_w$，其所在胞元对全局能量的贡献是 $(5/3)^m E(u_w)$（见命题 6.1），对 $\|\cdot\|_2^2$ 的贡献是 $3^{-m}\|u_w\|_2^2$（见 (8.1)）。两者之比乘了 $5^m$。共同的角点在 $L^2$ 中是零测集，且能量按胞元相加；故在 $H$ 中可把每个胞元上缩放后的谱基作零延拓，得到整个 $H$ 的正交归一基。在约束空间中测试时，弱等式只在对应胞元上有贡献，得到上述特征值和重数。这里是受约束空间的谱，不能把每个零延拓直接叫作全垫片的原特征函数。

**定理 9.3（计数夹逼与谱幂次）。** 对 $m\ge0$ 和实数 $\Lambda$，
$$
3^m N(\Lambda/5^m)\le N(\Lambda)\le
3^mN(\Lambda/5^m)+|V_m|-3.
\tag{9.3}
$$
特别地，令 $\alpha=\log3/\log5$。存在正常数 $b_1,b_2$，使足够大的 $\Lambda$ 满足
$$
b_1\Lambda^\alpha\le N(\Lambda)\le b_2\Lambda^\alpha.
\tag{9.4}
$$

**证明。** (8.5) 等价于：$N(\Lambda)$ 是所有非零元素的能量商都不超过 $\Lambda$ 的子空间的最大维数。受约束空间是一部分试探空间，所以其计数不超过全空间。反向，从原谱中 $\lambda_j\le\Lambda$ 的特征函数取张成空间，与 $V_m$ 内新增点上的零值约束相交，维数至多损失 $|V_m|-3$，且所有保留下来的非零元素能量商仍不超过 $\Lambda$。这个交空间位于 $\mathcal F_m^0$，用命题 9.2 即得上界。

若 $\Lambda\ge\lambda_1$，取 $m=\lfloor\log_5(\Lambda/\lambda_1)\rfloor$，使 $1\le N(\Lambda/5^m)\le N(5\lambda_1)<\infty$。由练习 8.1，$|V_m|-3=(3^{m+1}-3)/2\le(3/2)3^m$。于是 (9.3) 将 $N(\Lambda)$ 夹在 $3^m$ 和固定常数乘 $3^m$ 之间，而 $3^m$ 只与 $\Lambda^\alpha$ 相差固定乘数，得到 (9.4)。这不证明 $N(\Lambda)/\Lambda^\alpha$ 有常数极限；它证明的是上下界共享一个幂次。

## 9.3　热迹量到的是同一个幂次

定义 $Z(t)=\sum_j e^{-t\lambda_j}$。由 Tonelli 定理，
$$
Z(t)=t\int_0^\infty e^{-t\Lambda}N(\Lambda)\,d\Lambda.
\tag{9.5}
$$
因为每个 $e^{-t\lambda_j}$ 都是从 $\lambda_j$ 到无穷的 $t e^{-t\Lambda}$ 积分。由 (9.4)，$Z(t)$ 对每个正 $t$ 有限，改变变量 $r=t\Lambda$ 可得 $Z(t)=O(t^{-\alpha})$ 当 $t\downarrow0$。同时 $Z(t)\ge e^{-1}N(1/t)$，给出同幂次的正下界。在这个意义下，垫片的谱维数为 $d_s=2\alpha=2\log3/\log5$：它来自短时热迹对应的指数 $d_s/2$，不等于嵌入平面的维数。

## 习题

[查看本章题解](SOLUTIONS.md#第九章)

<div data-mb-exercise="ch09-ex01">

**练习 9.1。** 把一个 $\|\cdot\|_2$ 范数为 $1$ 的特征函数 $\phi_j$ 放进单个 $m$ 级胞元并作零延拓。求使其仍归一的振幅因子，并验证相应的受约束特征值。

</div>

<div data-mb-exercise="ch09-ex02">

**练习 9.2。** 只用 $m=1$ 的计数夹逼，证明 $\lambda_3\le5\lambda_1\le\lambda_4$。说明特征值重合时为什么仍要使用不严格的不等式。

</div>

<div data-mb-exercise="ch09-ex03">

**练习 9.3。** 对 $f\in H$ 证明 $E(P_tf)\le(2et)^{-1}\|f\|_2^2$，并证明 $\frac{d}{dt}\|P_tf\|_2^2=-2E(P_tf)$ 对 $t>0$ 成立。

</div>

<div data-mb-exercise="ch09-ex04">

**练习 9.4。** 设第一特征值的重数为 $k$，证明 $e^{t\lambda_1}Z(t)\to k$ 当 $t\to\infty$，并与短时间时 $Z(t)$ 的行为区分。

</div>

<div data-mb-exercise="ch09-ex05">

**练习 9.5。** 令 $N_m^0$ 和 $Z_m^0$ 分别是把 $V_m$ 全部定为零后所得谱的计数与热迹。给出 $Z_m^0(t)$ 的精确缩放，并证明 $0\le Z(t)-Z_m^0(t)\le |V_m|-3$。

</div>

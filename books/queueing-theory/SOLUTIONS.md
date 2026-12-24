# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 题解。** 令 $p=\lambda/(\lambda+\mu)$、$r=\mu/(\lambda+\mu)$。命题 1.2 中标记独立于铃声次数，故给定 $N(t)=2$，两次标记仍独立。两次到达使人数变成 $2$，概率为 $p^2$；先服务后到达使人数变成 $1$，概率为 $rp$；先到达后服务以及两次都标为服务，都会使最终人数为 $0$，概率之和为 $pr+r^2=r$。所以
$$
\mathbb P_0(X(t)=j\mid N(t)=2)=
\begin{cases}
r,&j=0,\\
rp,&j=1,\\
p^2,&j=2,\\
0,&j\ge3.
\end{cases}
$$

在这两个以零人结束的标记序列中，只有两次都是服务标记才会始终空队。先到达后服务的情形中，两声铃之间有一位顾客。因此在 $N(t)=2$ 且 $X(t)=0$ 的条件下，所求概率是
$$
\frac{r^2}{pr+r^2}=r=\frac{\mu}{\lambda+\mu}.
$$

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 题解。** 已知有平稳分布，由定理 1.5，$\rho=\lambda/\mu$ 在 $(0,1)$ 内。对该定理的几何概率求尾和，得到 $\mathbb P_\pi(X(0)\ge1)=\rho$，$\mathbb P_\pi(X(0)\ge2)=\rho^2$。后一事件包含于前一事件，故题给条件概率为 $\rho^2/\rho=\rho$。所以
$$
\rho=\frac35,\qquad \pi_0=1-\rho=\frac25.
$$
所有可能的速率对是 $(\lambda,\mu)=(3u/5,u)$，其中 $u>0$。每一对都满足 $\lambda<\mu$，按定理 1.5 确实具有所需的平稳分布。

命题 1.2 的空态停留时间服从参数为 $\lambda$ 的指数分布，均值为 $1/\lambda$。若均值为 $1/6$，则 $\lambda=6$；结合 $\lambda/\mu=3/5$，得到 $\mu=10$。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 题解。** 如定理 1.5 的证明，令 $J_n=\lambda\pi_n-\mu\pi_{n+1}$。内部平衡方程给出 $J_{n-1}=J_n$ 对所有 $n\ge1$ 成立，因此 $J_n$ 是常数。另一方面，$\pi_n\ge0$ 且 $\sum_{n\ge0}\pi_n=1$，所以 $\pi_n\to0$，从而 $J_n\to0$。这个常数只能是零，特别地 $J_0=0$，正是零态平衡方程。这样 $\pi$ 满足式 (1.1) 的全部方程，即 $\pi Q=0$；由命题 1.4，$\pi$ 是平稳概率分布。

若不要求可归一化，取 $\lambda=\mu=1$，令 $a_n=n+1$（$n\ge0$）。对 $n\ge1$，
$$
a_{n-1}-2a_n+a_{n+1}=n-2(n+1)+(n+2)=0.
$$
但在零态，$a_1-a_0=2-1=1\ne0$。这个非负数列确实满足内部方程而不满足边界方程；它的总和发散，不能用作前一问的概率向量。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 题解。** 仍用速率 $c=\lambda+\mu$ 的时钟，沿用命题 1.2 的独立标记，只把满态 $K$ 的到达标记改为原地停留。空态停留到第一声到达铃；满态停留到第一声服务铃。对后一情形，把命题 1.2 中计算空态停留时间时的两种标记互换，就得到参数为 $\mu$ 的指数停留时间。其余状态的规则不变，所以这只时钟给出有限容量模型的实际跳跃规律。

记一次响铃的转移矩阵为 $P^{(K)}$。第 $K$ 行只有 $P^{(K)}_{K,K}=\lambda/c$ 和 $P^{(K)}_{K,K-1}=\mu/c$ 非零。与命题 1.4 一样，给定铃数为 $k$ 时的转移矩阵为 $(P^{(K)})^k$，因为标记独立于铃数。于是 $vP^{(K)}=v$ 足以保证概率向量 $v$ 在连续时间平稳。反过来，短时间内响至少两次的概率为 $O(h^2)$，故
$$
vT_h^{(K)}-v=ch\bigl(vP^{(K)}-v\bigr)+O(h^2)
$$
逐坐标成立，其中 $T_h^{(K)}$ 是这个模型的时间 $h$ 转移矩阵。若 $v$ 平稳，除以 $ch$ 取极限即得 $vP^{(K)}=v$。

对 $0\le n<K$，令 $J_n=\lambda v_n-\mu v_{n+1}$。将 $vP^{(K)}=v$ 写成平衡方程，在零态、内部和满态依次得到
$$
J_0=0,\qquad J_{n-1}-J_n=0\quad(1\le n<K),\qquad J_{K-1}=0.
$$
当 $K=1$ 时没有内部方程，零态方程已经给出唯一一条边的零净流量。当 $K>1$ 时，从零态依次推出每条边的净流量均为零。令 $\rho=\lambda/\mu$，则 $v_{n+1}=\rho v_n$，归一化后只能得到
$$
\pi_n^{(K)}=\frac{\rho^n}{\displaystyle\sum_{j=0}^K\rho^j}
\qquad(0\le n\le K).
$$
分母有限且为正，且此向量使每条边的净流量都为零，满足包括两端在内的全部平衡方程。因此它是唯一的平稳概率分布。

当 $\lambda=\mu$ 时，$\rho=1$，人数均匀分布在 $\{0,\ldots,K\}$ 上。平均系统人数为
$$
\frac{1}{K+1}\sum_{n=0}^K n=\frac K2.
$$

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 题解。** 令 $\rho=\lambda/\mu$。固定 $m\ge0$，只需考察 $K\ge m$ 的情形。由练习 1.4 的分布，平稳系统人数不超过 $m$ 的概率为
$$
\sum_{n=0}^{m}\pi_n^{(K)}
=\frac{\displaystyle\sum_{n=0}^{m}\rho^n}
       {\displaystyle\sum_{n=0}^{K}\rho^n}.
$$
若 $\lambda<\mu$，分母趋于 $1/(1-\rho)$，故极限为 $1-\rho^{m+1}$。这恰是定理 1.5 中无限容量队列在平稳时人数不超过 $m$ 的概率。

若 $\lambda=\mu$，上式等于 $(m+1)/(K+1)$，趋于零。若 $\lambda>\mu$，分母至少为 $\rho^K$，趋于无穷，而分子固定，所以极限也是零。在这两种情形下，对每个固定状态 $n$，其概率不超过人数至多为 $n$ 的概率，故 $\pi_n^{(K)}\to0$。所有坐标的极限都是零，总和为零而非一。每个有限容量系统都有平稳概率分布，并不意味着这些概率逐项取极限后仍构成一份分布。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 题解。** 时刻 $0,2,3,4$ 入队的四位计入 $A(5)$，时刻 $5$ 的来客不计。因此 $A(5)=4$，完整逗留时间之和为 $4+0+2+3=9$，所以 $\overline W_5=9/4$。

开窗前来的两位中，在时刻 $0$ 离队的那位不贡献窗内面积，另一位贡献 $1$，故 $I_5=1$。窗内来客中只有时刻 $4$ 入队的那位在时刻 $5$ 之后仍逗留，余下 $7-5=2$ 个时间单位，故 $R_5=2$。由命题 2.2，面积为 $9+1-2=8$，所以 $L_5=8/5$。

直接核对：$[0,1)$ 有两人，$[1,3)$ 有一人（时刻 $2$ 的零逗留不增加人数），$[3,5)$ 始终有两人，虽然在时刻 $4$ 换了一位。面积为 $2\cdot1+1\cdot2+2\cdot2=8$。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 题解。** 对 $T>h$，若窗内来客有 $d_i>T$，则 $a_i=d_i-W_i>T-h$。他在关窗后的逗留时间也不超过 $h$，由命题 2.2 的补项定义，
$$
0\le\frac{R_T}{T}
\le h\frac{A(T)-A(T-h)}{T}.
$$
上界中，$A(T)/T\to\lambda$，而
$$
\frac{A(T-h)}{T}
=\frac{A(T-h)}{T-h}\frac{T-h}{T}
\longrightarrow\lambda.
$$
因此 $R_T/T\to0$。若 $L_T\to L<\infty$，定理 2.5 的条件均已满足，故 $\overline W_T\to L/\lambda$。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 题解。** 以小时为时间单位，平稳条件要求 $\mu>6$，而 $5$ 分钟等于 $1/12$ 小时。由例 2.8，纯等候要求是
$$
\frac{6}{\mu(\mu-6)}\le\frac1{12}
\quad\Longleftrightarrow\quad
\mu(\mu-6)\ge72
\quad\Longleftrightarrow\quad
(\mu-12)(\mu+6)\ge0.
$$
由于 $\mu>6$，最小速率是每小时 $12$ 次。此时平均纯等候恰为 $5$ 分钟，平均逗留为 $10$ 分钟。

若限制的是平均逗留，则例 2.8 给出 $1/(\mu-6)\le1/12$，即 $\mu\ge18$。最小速率改为每小时 $18$ 次。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 题解。** 两种记录都只有有限位初始顾客，每个有限窗口内只有有限位来客，且人人在有限时间内离队。甲的每个逗留区间长 $3$，相邻入队间隔为 $1$，所以任意时刻恰有三人在系统内。乙的逗留长度恰等于入队间隔，任意时刻都有一人。因此 $\mathbb E N(t)=(3+1)/2=2$，不依赖于 $t$。

每种记录都每隔一个单位重复相同的入队位置与逗留长度，所以各整数单位窗内的相对记录同分布。甲在一个单位窗内有一位来客，乙有两位，故 $\lambda=(1+2)/2=3/2$。命题 2.7 给出 $W=2/(3/2)=4/3$。也可直接核对：单位窗内来客的逗留总和在甲、乙两种情形下分别为 $3$ 和 $1$，其期望为 $2$。

若先按每条记录计算 $\overline W_1$，得到的却分别是 $3$ 和 $1/2$，再取期望得 $7/4$，并不等于 $4/3$。前一种顾客均值中，乙贡献了两位顾客；后一种算法给两种记录同样大的权重。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 题解。** 记 $S_n=\sum_{i=1}^n W_i$，并取 $S_0=0$。对 $n\ge2$，
$$
\frac{W_n}{n}
=\frac{S_n}{n}-\frac{n-1}{n}\frac{S_{n-1}}{n-1}
\longrightarrow w-w=0.
$$
这还推出 $M_n/n\to0$，其中 $M_n=\max_{1\le i\le n}W_i$。事实上，给定 $\varepsilon>0$，充分靠后的 $i$ 都有 $W_i\le\varepsilon i$，因而在 $i\le n$ 时不超过 $\varepsilon n$；前面固定有限项的最大值除以 $n$ 则趋于零。

由于 $A(T)/T\to\lambda>0$，有 $A(T)\to\infty$，从而 $M_{A(T)}/T\to0$。给定 $0<\delta<1$，当 $T$ 充分大时，窗内来客的逗留时间均不超过 $\delta T$。若某位窗内来客在 $T$ 后才离队，就必有 $a_i>(1-\delta)T$。每位跨过右端的顾客，其剩余逗留不超过自己的完整逗留，故
$$
0\le R_T\le S_{A(T)}-S_{A((1-\delta)T)}.
$$
右端除以 $T$ 后，第一项趋于 $\lambda w$，第二项趋于 $(1-\delta)\lambda w$：两项都可拆成每位顾客的平均逗留与按 $T$ 归一的入队人数之积。因此 $\limsup_{T\to\infty}R_T/T\le\delta\lambda w$。令 $\delta$ 下降到零，得到 $R_T/T\to0$。又因 $\overline W_T=S_{A(T)}/A(T)\to w$，定理 2.5 给出 $L_T\to\lambda w$。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 答案。**　由命题 3.2，$\rho=1$ 时所有 $K+1$ 个状态等概率。命题 3.4 给出
$$
b=\frac1{K+1},\qquad
\lambda_{\mathrm{eff}}=\mu\frac K{K+1}.
$$
把 $0,1,\ldots,K$ 等权平均，得到 $L=K/2$。服务中的平均人数为 $1-p_0=K/(K+1)$，故
$$
L_q=L-(1-p_0)=\frac{K(K-1)}{2(K+1)}.
$$
由命题 3.6，
$$
W=\frac L{\lambda_{\mathrm{eff}}}=\frac{K+1}{2\mu},
\qquad
W_q=\frac{L_q}{\lambda_{\mathrm{eff}}}=\frac{K-1}{2\mu}.
$$
所以固定 $\mu$ 时，每增加一个位置，阻塞概率严格下降，而已接纳顾客的平均等候时间增加 $1/(2\mu)$。$K=1$ 时 $W_q=0$，但 $b=1/2$。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 答案。**　这里 $\rho=2$。由命题 3.2 和 3.4，
$$
b=\frac{2^K}{2^{K+1}-1}=\frac1{2-2^{-K}}.
$$
要求 $b\le 11/20$，等价于 $2-2^{-K}\ge 20/11$，即 $2^{-K}\le 2/11$。$K=2$ 时 $2^{-K}=1/4$，仍然太大；$K=3$ 时 $2^{-K}=1/8$，满足要求。因为 $2^{-K}$ 随 $K$ 严格降小，最小总容量是 $3$，其中一个是服务位，所以至少需要 **两个等候位**。

此时 $b=8/15$，吞吐量为 $10(1-8/15)=14/3$ 人每小时。对任意有限 $K$，分母 $2-2^{-K}$ 都严格小于 $2$，所以 $b>1/2$。增加等候位可以使阻塞概率接近 $50\%$，但不能用有限容量达到这个要求。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 答案。**　先看所有尝试。在命题 3.4 的短区间计算中，把左端状态为 $K$ 的指示变量换成左端状态为 $n$ 的指示变量。此时近似计数的期望为 $\lambda hp_n$。只有一次尝试且尝试前没有服务完成时，近似计数和实际看见状态 $n$ 的尝试数相同；其余情形的期望误差仍由 $(\lambda\mu+\lambda^2)h^2$ 控制。等分窗口并让分段数趋于无穷，得到看见状态 $n$ 的尝试强度为 $\lambda p_n$。

当 $0\le n<K$ 时，这些尝试全部被接纳；看见 $K$ 的则全部被拒。用各状态的接纳强度除以命题 3.4 给出的总接纳强度，得到
$$
\Pr(J=n)=\frac{\lambda p_n}{\lambda(1-p_K)}
=\frac{\rho^n}{\sum_{j=0}^{K-1}\rho^j},\qquad 0\le n<K.
$$
不用等候等价于 $J=0$，概率为 $p_0/(1-p_K)=1/\sum_{j=0}^{K-1}\rho^j$。

给定 $J=n>0$，等候时间由当前顾客的剩余服务时间与其余 $n-1$ 人的完整服务时间组成。由指数分布的无记忆性和先到先服务，条件均值为 $n/\mu$；$n=0$ 时也符合这个式子。因此
$$
W_q=\frac{\mathbb E J}{\mu}
   =\frac{\sum_{n=0}^{K-1}n\rho^n}
          {\mu\sum_{j=0}^{K-1}\rho^j}.
$$

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 答案。**　用下标标明总容量。由命题 3.2 和 3.4，$\rho>0$ 时
$$
\frac1{b_K}=\frac{\sum_{n=0}^K\rho^n}{\rho^K}
=\sum_{j=0}^K\rho^{-j}.
$$
从 $K$ 增至 $K+1$，右端多了一个正项，所以 $b_{K+1}<b_K$。由于 $\lambda$ 固定且为正，$\lambda_{\mathrm{eff},K}=\lambda(1-b_K)$ 严格上升。

再看人数。容量为 $K+1$ 时，在条件“人数不超过 $K$”下，各状态的权重仍是 $1,\rho,\ldots,\rho^K$，归一化后就是容量为 $K$ 的平稳分布。唯一剩下的状态是 $K+1$，概率为 $b_{K+1}$。所以
$$
L_{K+1}=(1-b_{K+1})L_K+b_{K+1}(K+1).
$$
因为 $L_K\le K$ 且 $b_{K+1}>0$，有 $L_{K+1}>L_K$。

仅凭 $L$ 和有效到达率都上升，还不能判断两个量的商。改用练习 3.3：容量为 $K$ 时，获准进入的人所见人数的权重为 $1,\rho,\ldots,\rho^{K-1}$，与容量为 $K-1$ 时的平稳人数权重相同。因此 $W_{q,K}=L_{K-1}/\mu$，这里为方便也记 $L_0=0$。上面的人数比较式在 $K=0$ 时同样成立：原来只有状态 $0$，新增的状态 $1$ 有正概率。于是对每个 $K\ge 1$，
$$
W_{q,K+1}-W_{q,K}=\frac{L_K-L_{K-1}}{\mu}>0.
$$

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 答案。**　一次接纳发生后，唯一的位置立即被占用。下一次接纳要先等这一位顾客服务完成，再等完成后的第一次尝试。记这两段时间为 $S$ 和 $E$，则 $G=S+E$。

$S$ 服从速率为 $\mu$ 的指数分布。一次尝试是否被接纳，由该次尝试及此前的历史决定，不使用后续的到达间隔。因此从这次接纳往后，未来的尝试仍是速率为 $\lambda$ 的泊松流，且独立于新开始的服务时长。给定 $S=s$，从时刻 $s$ 等到下一次尝试的时间服从速率为 $\lambda$ 的指数分布，其分布不随 $s$ 改变。因此 $E$ 与 $S$ 独立，且
$$
\mathbb E G=\frac1\mu+\frac1\lambda,\qquad
\frac1{\mathbb E G}=\frac{\lambda\mu}{\lambda+\mu}.
$$
命题 3.2 在 $K=1$ 时给出 $p_0=\mu/(\lambda+\mu)$，命题 3.4 给出的接纳强度为 $\lambda p_0$，与上述倒数一致。

但接纳流不是齐次泊松过程。对 $h>0$，若 $G\le h$，则 $S$ 与 $E$ 都不超过 $h$，所以
$$
\Pr(G\le h)\le (1-e^{-\mu h})(1-e^{-\lambda h})
\le\lambda\mu h^2.
$$
因此 $\Pr(G\le h)/h$ 在 $h$ 趋于零时趋于零。正速率 $r$ 的齐次泊松过程在一次到达后的下一段间隔服从指数分布，该比值会趋于 $r>0$。两者不同：服务完成和新的尝试这两件事，都必须在下一次接纳之前发生。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 题解。** 用小时作单位，$c=3$、$\lambda=4$、$\mu=2$，所以 $a=2$、$\rho=2/3<1$。由命题 4.3，
$$
\pi_0^{-1}=1+2+\frac{2^2}{2!}+\frac{2^3}{3!(1-2/3)}=9,
\qquad
\pi_3=\frac19\frac{2^3}{3!}=\frac4{27}.
$$
来客看到无人排队，意味着 $N^-\le 3$；自己必须等，意味着 $N^-\ge 3$。两者同时发生恰好是 $N^-=3$。按命题 4.6，概率为 $4/27$。

命题 4.7 给出 $C(3,2)=\pi_3/(1-\rho)=4/9$，衰减速率为 $3\mu-\lambda=2$。因此
$$
\Pr(W_q>1/2)=\frac4{9e}.
$$
在平稳时刻，系统有 $3+k$ 人时，排队人数为 $k$。用命题 4.3 的几何尾，平均排队人数为
$$
\sum_{k=0}^\infty k\pi_{3+k}
=\pi_3\frac{\rho}{(1-\rho)^2}
=\frac89.
$$
这也等于实际进入率 $4$ 乘以平均等待 $(4/9)/2$ 小时。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 题解。** 因为 $0<\lambda<c\mu$，命题 4.3 和 4.6 给出 $\Pr(N^-=c+1)=\pi_{c+1}>0$，故条件概率有定义。看到 $c+1$ 人时，所有窗口都忙，另有一人排在前面。第一次办完时，那个人先开始服务；第二次办完才轮到这名来客。

按命题 4.7 的证明，直到来客开始服务，完成间隔可用独立的参数 $c\mu$ 的指数间隔表示。等待是两段间隔之和，故条件均值为 $2/(c\mu)$。等待超过 $t$ 等价于速率 $c\mu$ 的计数钟在时间 $t$ 内响零次或一次。因此对每个 $t\ge 0$，
$$
\Pr(W_q>t\mid N^-=c+1)=e^{-c\mu t}(1+c\mu t).
$$
这个尾函数在 $t=0$ 的右导数为零，而任何正速率的指数尾在零点的右导数都严格为负。因此该条件分布不是指数分布。命题 4.7 的指数尾是对所有会导致等待的队长混合之后得到的。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 题解。** 状态只有 $0,1,2$。门口到达在状态 $0,1$ 使人数上跳，在状态 $2$ 则被拒绝，人数不变。状态 $1,2$ 的完成率分别为 $\mu,2\mu$。沿用命题 4.3 的相邻状态流量论证，
$$
2\mu\pi_0=\mu\pi_1,\qquad 2\mu\pi_1=2\mu\pi_2.
$$
由 $\pi_0+\pi_1+\pi_2=1$，得 $(\pi_0,\pi_1,\pi_2)=(1/5,2/5,2/5)$。这组概率确实平稳：取速率 $4\mu$ 的泊松钟，给门口到达保留固定的 $1/2$ 抽签概率，在状态 $2$ 抽到该签时不跳；其余签按相应完成率安排下跳。上面两式使每条边的双向流量相等，故每次钟响都保持这组概率。

同命题 4.6 的抽样论证，门口到达签与响前状态独立，所以门口来客看到状态 $2$ 的概率为 $\pi_2$，即拒绝概率为 $2/5$。于是有效到达率是
$$
2\mu(1-2/5)=\frac65\mu.
$$
每个获准进入的人都立即开始服务。若改为无限等待，到达率恰等于两窗全忙时的服务率，反例 4.4 给出此时没有平稳队长分布，因而不能使用稳态等待概率。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 题解。** 令 $\rho=\lambda/(2\mu)$。两种方案都满足命题 4.3 的平稳条件。快窗按命题 4.7 取 $c=1$、服务率 $2\mu$，等待概率为 $\rho$。双窗按命题 4.8 的共享公式，等待概率为 $2\rho^2/(1+\rho)$。两者的等待尾衰减速率相同，都是 $2\mu-\lambda$。由命题 4.7 的均值公式，
$$
\mathbb E W_{\text{快窗}}-\mathbb E W_{\text{双窗}}
=\frac{\rho-2\rho^2/(1+\rho)}{2\mu-\lambda}
=\frac{\rho}{2\mu(1+\rho)}>0.
$$
所以双窗的平均等待较短。

从到达到离开的时间还要加上本人的服务时间。双窗中每人平均办 $1/\mu$，快窗中每人平均办 $1/(2\mu)$。记两种逗留时间为 $T_{\text{双窗}}$ 和 $T_{\text{快窗}}$，则
$$
\mathbb E T_{\text{双窗}}-\mathbb E T_{\text{快窗}}
=\frac1\mu-\frac1{2\mu}-\frac{\rho}{2\mu(1+\rho)}
=\frac1{2\mu(1+\rho)}>0.
$$
因此快窗虽然平均等得更久，却能让来客平均更早离开。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 题解。** 令 $x=p\lambda$、$y=(1-p)\lambda$。命题 4.8 证明中的泊松分流计算给出两条独立的到达流，速率分别为 $x,y$。由命题 4.3，两条单窗队能同时平稳运行当且仅当 $x<\mu$ 且 $y<\mu$。充分时可分别取各自的平稳分布并独立运行；若其中一队没有平稳分布，整体的平稳分布也不可能有这一队的平稳边际。因此范围是
$$
[0,1]\cap(1-\mu/\lambda,\ \mu/\lambda).
$$
没有到达的那条队在稳态为空。

在稳定范围内，典型到达按输入率分别以权重 $x/\lambda$ 和 $y/\lambda$ 进入两队。对正输入率的一队，命题 4.7 给出平均等待 $(x/\mu)/(\mu-x)$ 或 $(y/\mu)/(\mu-y)$。输入率为零的一队不贡献等待。故总输入的平均等待为
$$
\frac1{\lambda\mu}\left(\frac{x^2}{\mu-x}+\frac{y^2}{\mu-y}\right).
$$
利用 $z^2/(\mu-z)=\mu^2/(\mu-z)-\mu-z$，以及 $x+y=\lambda$ 固定，最小化上式等价于最小化 $1/u+1/v$，其中 $u=\mu-x>0$、$v=\mu-y>0$，且 $u+v=2\mu-\lambda$ 固定。由于
$$
\frac1u+\frac1v-\frac4{u+v}=\frac{(u-v)^2}{uv(u+v)}\ge 0,
$$
等号只在 $u=v$ 时成立，即 $p=1/2$。这个取值满足稳定条件。最后，命题 4.8 给出共享方案的等待尾严格小于等概率分流的等待尾；积分后，共享方案的平均等待也严格更短。所以最优的固定概率分流仍达不到共享方案的平均等待。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 题解。** 这里 $a=3/2$。由命题 5.3，三个状态的权重为 $1,3/2,9/8$，总和是 $29/8$。因此
$$
(p_0,p_1,p_2)=\left(\frac8{29},\frac{12}{29},\frac9{29}\right).
$$
由命题 5.6，阻塞率是 $p_2=9/29$。每小时平均拒绝 $3(9/29)=27/29$ 个，有效到达率为 $3(1-9/29)=60/29$ 个每小时。平均忙台数为
$$
0p_0+1p_1+2p_2=\frac{12+18}{29}=\frac{30}{29}.
$$
这也等于有效到达率除以单台服务速率，即 $(60/29)/2$。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 题解。** 负荷参数为 $a=6/2=3$。令 $b_c=B_c(3)$。命题 5.6 给出 $b_0=1$ 和 $b_c=3b_{c-1}/(c+3b_{c-1})$。从第一台开始，逐次代入：
$$
\begin{aligned}
b_1&=\frac{3}{1+3}=\frac34,\\
b_2&=\frac{9/4}{2+9/4}=\frac9{17},\\
b_3&=\frac{27/17}{3+27/17}=\frac9{26},\\
b_4&=\frac{27/26}{4+27/26}=\frac{27}{131},\\
b_5&=\frac{81/131}{5+81/131}=\frac{81}{736}.
\end{aligned}
$$
$0$ 到 $4$ 台的五个值中，最小的是 $27/131$，仍大于 $12\%$；五台时的 $81/736$ 约为 $11.01\%$，已不超过要求。故最少需要 **五台**。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 题解。** 若 $a>0$，由命题 5.6 将阻塞率取倒数，并令 $j=c-k$，得
$$
\frac{1}{B_c(a)}
=\sum_{k=0}^{c}\frac{c!}{k!}a^{k-c}
=\sum_{j=0}^{c}\frac{c!}{(c-j)!}\frac{1}{a^j}.
$$
把 $c$ 换成 $c+1$ 时，$j=0$ 项仍是 $1$；对 $1\le j\le c$，系数增大的倍数是 $(c+1)/(c+1-j)>1$。此外还多出一个为正的 $j=c+1$ 项。因此倒数严格增大，阻塞率严格减小。这个比较也涵盖 $c=0$：此时原和式只有 $j=0$ 项。

固定 $c\ge1$ 时，倒数和式中至少有一项含正次幂的 $1/a$，其余各项也不随 $a$ 增大而增大，所以倒数在 $a>0$ 上严格递减，$B_c(a)$ 严格递增。再由 $B_c(0)=0$ 与 $B_c(a)>0$（$a>0$），可把递增区间延至 $a=0$。但 $c=0$ 时 $B_0(a)=1$ 恒成立，没有递增。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 题解。** 令 $S=\sum_{k=0}^{c-1}a^k/k!$，$w=a^c/c!$。命题 5.6 和 5.8 分别给出 $B_c(a)=w/(S+w)$ 和 $C_c(a)=w/((1-\rho)S+w)$。将后一个式子的分子、分母同除以 $S+w$，得到
$$
C_c(a)=\frac{B_c(a)}{1-\rho(1-B_c(a))}.
$$
因为 $0<\rho<1$ 且 $0<B_c(a)<1$，右侧的分母严格介于 $0$ 和 $1$ 之间，所以 $C_c(a)>B_c(a)$。

当 $a\uparrow c$ 时，$S$ 和 $w$ 都趋向有限正数，$\rho\uparrow1$。于是
$$
\lim_{a\uparrow c} C_c(a)=1,\qquad
\lim_{a\uparrow c} B_c(a)=
\frac{c^c/c!}{\displaystyle\sum_{k=0}^{c}c^k/k!}<1.
$$
第一个极限不是临界点的平稳概率。根据命题 5.8，$a=c$ 时无限等候系统没有平稳人数分布；有极限的是从可平稳的参数一侧算出的概率。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 解。** 从 $1$ 开始，逐步取正部给 $(W_1,W_2,W_3,W_4,W_5)=(3,2,5,0,1)$；从 $0$ 开始，则为 $(2,1,4,0,1)$。第一次相等在 $n=4$，共同值为零。式（6.2）在 $n=4$ 的非初始候选量为 $0,-5,3-5,-1+3-5$，最大值是零；全段净输入是 $-1$，故初始项分别为 $1-1=0$、$0-1=-1$，两次取最大值都得到零。之后使用同一输入，所以已经合并的两条路径不会再次分开。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解。** 若 $s<a$，记 $d=a-s>0$，式（6.1）成为 $W_{n+1}=(W_n-d)_+$，归纳得 $W_n=(w-nd)_+$。它最迟在 $n=\lceil w/d\rceil$ 时到达零，零态保持不变，唯一不变概率为 $\delta_0$：即使初始值随机但有限，路径也最终为零，任何不变分布必与这个极限相同。若 $s=a$，递推等于恒等变换，$W_n=w$，每一种初值概率律都不变。若 $s>a$，每步都加上正数 $s-a$，故 $W_n=w+n(s-a)\to\infty$，没有有限的不变概率分布。三个情形不能只用“到达间隔和服务时长都没随机性”来概括，关键是净工作量的符号。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解。** 令 $q=1-p$。对 $j\ge1$，链以概率 $p$ 向上一步、以概率 $q$ 向下一步；在 $0$ 处下降被截为留在 $0$。取 $r=p/q<1$，则 $\pi_j=(1-r)r^j$ 归一化，而且每条相邻边都有 $\pi_jp=\pi_{j+1}q$。在 $j\ge1$，两条边给入流 $\pi_{j-1}p+\pi_{j+1}q=\pi_j q+\pi_jp=\pi_j$；在 $0$ 给入流 $\pi_0q+\pi_1q=\pi_0q+\pi_0p=\pi_0$，故确实不变。由定理 6.4 的唯一性，它就是所求等待分布。平均等待为
$$
(1-r)\sum_{j\ge0}jr^j=\frac{r}{1-r}=\frac{p}{1-2p}.
$$

在 $p=q=1/2$ 时，零态的平稳式要求 $\pi_1=\pi_0$，其余状态的平稳式要求 $\pi_{j+1}=2\pi_j-\pi_{j-1}$。归纳得全部概率都相同，不可能归一化。因此这个零漂移随机模型与习题 6.2 中的零漂移确定模型不同，整数状态下没有不变概率。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 解。** 反向输入 $Z_{-1},Z_{-2},\ldots$ 和前向输入有同一独立同分布的律，故 $W_0^*$ 与 $\sup_{n\ge0}Q_n$ 同分布，其中 $Q_0=0$、$Q_n=\sum_{j=0}^{n-1}Z_j$。在负漂移下，$Q_n\to-\infty$ 几乎处处，故其上确界在某个有限时点取到。令 $M_n=e^{\theta Q_n}$，独立性给 $\mathbb E[M_{n+1}\mid Z_0,\dots,Z_{n-1}]=M_n\,\mathbb E e^{\theta Z_0}\le M_n$。令 $\tau$ 为第一次 $Q_n\ge b$ 的时刻，未达到时取 $\infty$。对每个确定 $N$，有
$$
M_{\tau\wedge N}=1+\sum_{n=0}^{N-1}1_{\{\tau>n\}}(M_{n+1}-M_n).
$$
事件 $\{\tau>n\}$ 只依赖前 $n$ 项，故每个增量的期望非正，$\mathbb E M_{\tau\wedge N}\le1$。又在 $\{\tau\le N\}$ 上 $M_{\tau\wedge N}\ge e^{\theta b}$，而其他事件上仍非负，所以 $\mathbb P(\tau\le N)\le e^{-\theta b}$。让 $N\to\infty$ 得 $\mathbb P(W_0^*\ge b)\le e^{-\theta b}$。

对练习 6.3，取 $\theta=\log(q/p)>0$，$p e^\theta+q e^{-\theta}=q+p=1$。对任意正整数 $b$，由其平稳几何律，$\mathbb P(W_0^*\ge b)=r^b=e^{-\theta b}$，所以这时界取等。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 解。** 对固定 $z$，映射 $u\mapsto(u+z)_+$ 单调且 Lipschitz 常数为 $1$：若 $u\ge v$，两者都在正半轴时差不变，都被截到零时差为零，横跨截点时差不会超过 $u-v$。因此每一步都保持两路径的顺序，且等待差不增。

若某一步的全段净和不超过 $-w$，在式（6.2）中，由两种初值得到的初始项均不大于零。另一组候选值是相同的后缀和，且含零；所以这一步两者的最大值必相同，今后沿同一输入不再分开。负漂移的独立同分布、可积情形，强大数定律给全段净和几乎必然趋于负无穷；对于固定有限 $w$，上述充分条件因此几乎必然在有限一步成立。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解。** 确定服务给 $b(s)=e^{-sd}$、$\rho=\lambda d$。式（7.1）给
$$
w(s)=\frac{(1-\lambda d)s}{s-\lambda+\lambda e^{-sd}},\qquad
\mathbb P(W=0)=1-\lambda d.
$$
二阶服务矩为 $d^2$，所以 $\mathbb EW=\lambda d^2/[2(1-\lambda d)]$。因 $\mathbb P(S>x)$ 在 $0\le x<d$ 恒为 $1$，在 $x\ge d$ 为零，式（7.3）是区间 $[0,d]$ 上的均匀分布；端点取值不影响密度。代入 $\lambda=1/2,d=1$，得平均等待与零等待概率都为 $1/2$，前者的单位是时间，后者没有单位。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解。** 指数服务给 $b(s)=\mu/(\mu+s)$、$\rho=\lambda/\mu$。将式（7.1）的分母化为 $s(\mu+s-\lambda)/(\mu+s)$，于是
$$
w(s)=(1-\rho)\frac{\mu+s}{\mu-\lambda+s}
=(1-\rho)+\rho\frac{\mu-\lambda}{\mu-\lambda+s}.
$$
依命题 7.5 证明中的 Laplace 唯一性，这是权重 $1-\rho$ 的零点质量与权重 $\rho$、速率 $\mu-\lambda$ 的指数律的混合。故 $u\ge0$ 时，$\mathbb P(W>u)=\rho e^{-(\mu-\lambda)u}$，特别是 $\mathbb P(W>0)=\rho$。其期望为 $\rho/(\mu-\lambda)$，也可由 $m_2=2/\mu^2$ 代入式（7.2）核对。指数部分描述的是条件于正等待的时长，而不是整个等待律。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解。** 此时 $m_1=pb>0$、$m_2=pb^2$、$\rho=\lambda pb$。当 $0\le x<b$，$\mathbb P(S>x)=p$，在 $x\ge b$ 为零，所以式（7.3）的密度在 $[0,b)$ 为 $p/(pb)=1/b$，即均匀律。所求均值为
$$
\frac{\lambda pb^2}{2(1-\lambda pb)}.
$$
定时服务 $pb$ 仍有 $\rho=\lambda pb$，但二阶矩为 $(pb)^2$，故平均等待为 $\lambda p^2b^2/[2(1-\lambda pb)]$。前者除以后者为 $1/p$。两者的零等待概率仍相同；更大的平均延误来自一部分顾客遇到了更长的剩余服务时间。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解。** 给定密度的积分为 $\int_1^\infty\alpha x^{-1-\alpha}\,dx=1$。一阶矩和二阶矩分别为
$$
m_1=\alpha\int_1^\infty x^{-\alpha}\,dx=\frac{\alpha}{\alpha-1},
\qquad m_2=\alpha\int_1^\infty x^{1-\alpha}\,dx=+\infty.
$$
因此当 $0<\lambda<(\alpha-1)/\alpha$ 时，$\rho<1$，式（7.1）适用。零等待概率为 $1-\lambda\alpha/(\alpha-1)>0$，而式（7.2）给 $\mathbb EW=+\infty$。定理 6.4 用于构造平稳等待时只要求净输入可积且有负漂移；它保证上确界几乎处处有限，不保证这个上确界本身可积。因此有限的观测值、正的零等待概率和无穷的总体期望可以同时成立。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解。** 令 $K$ 为命题 7.5 的几何计数，$R_i$ 为相互独立的 $[0,d]$ 均匀变量。若 $K\le\lfloor u/d\rfloor$，则 $\sum_{i=1}^K R_i\le Kd\le u$。于是
$$
\mathbb P(W>u)\le\mathbb P(K\ge\lfloor u/d\rfloor+1)
=\rho^{\lfloor u/d\rfloor+1}.
$$
这一步只用了 $R_i\le d$，不需要知道它落入更小区间的概率。为下界，取 $k=\lfloor2u/d\rfloor+1$，只考虑 $K=k$ 且每个 $R_i>d/2$ 的事件。该事件中，和严格大于 $kd/2>u$，而其概率由独立性等于 $(1-\rho)\rho^k(1/2)^k$。由此得到所述下界；严格的越过号在 $u$ 恰为 $d$ 或 $d/2$ 的整数倍时也成立。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 题解。** 在任意时刻，距最近一次到达的相位 $U$ 均匀于 $[0,a)$，工作量为 $(d-U)_+$。所以它在零点有质量 $1-d/a$，在 $(0,d)$ 上有密度 $1/a$；条件于忙碌时是 $(0,d)$ 的均匀分布。而每份任务都在下一次到达前做完，因此到达前工作量恒为零。这里不能分解第八章证明中的“网格左端状态乘未来网格内到达数”的期望：观测到过去的到达相位以后，未来短段有没有到达便已能确定，未来增量不是 Poisson 独立增量。随机化相位只让系统的时间分布平稳，不会凭空给来客时钟独立增量。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 题解。** 到达前典型工作量的零概率为 $1-\rho$，由 PASTA 和忙率恒等式给出。到达后 $V(T^+)=V(T^-)+S$（这里 $V(T^+)$ 与右连续的 $V(T)$ 同值），$S>0$ 几乎必然，故零概率为零。式（8.2）对 $g(v)=e^{-sv}$、$\varphi(x)=e^{-sx}$ 给
$$
\mathbb E_{\mathrm{arr}}e^{-sV(T^+)}
 = b(s)\,\frac{(1-\rho)s}{s-\lambda+\lambda b(s)} .
$$
到达后的量额外包括当前到达的服务标记，甚至两个读数是否为空的概率都不同；右极限不属于新任务尚未进入时的一般时间状态。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 题解。** 两条独立的 Poisson 流叠加后的率为 $3/8$，典型到达的服务律是以 $2/3,1/3$ 的权重混合长度 $1,2$。负载为 $1/4\cdot1+1/8\cdot2=1/2$，也就是忙碌比例。每单位时间输入的二阶服务标记的期望为 $1/4\cdot1^2+1/8\cdot2^2=3/4$，故由式（8.4），
$\mathbb E V(0)=(3/4)/(2(1-1/2))=3/4$。先到先服务时，两类的典型来客都恰好等到此前的总积压完成；按类别分别使用 PASTA，等待均值都等于 $3/4$。服务类型的差别只影响各自的服务时长，并不改它们所见工时的分布。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 题解。** 对一般有限一阶矩，重复式（8.3）的逐路记账：$A(0,t]/t\to\rho$ 几乎必然，而平稳性、$V(0)$ 有限给 $(V(t)-V(0))/t\to0$ 依概率。因此忙碌比例按概率收敛。若二阶服务矩有限，则式（8.4）给 $\mathbb EV(0)<\infty$。对任一 $\varepsilon>0$，
$$
\sum_{n\ge1}\mathbb P(V(n)>\varepsilon n)
=\sum_{n\ge1}\mathbb P(V(0)>\varepsilon n)
\le \varepsilon^{-1}\int_0^\infty\mathbb P(V(0)>u)\,du<\infty.
$$
不要求 $V(n)$ 独立，Borel–Cantelli 第一引理与可数个 $\varepsilon$ 给出 $V(n)/n\to0$ 几乎必然。再由记账得到整数时刻忙碌比例的几乎必然收敛。对任意实 $t\ge1$，总忙时介于整数时刻 $\lfloor t\rfloor$ 与 $\lceil t\rceil$ 的总忙时之间，两端除以 $t$ 都趋于 $\rho$，给出连续时刻的结论。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 题解。** 观测流独立于整个系统，套用式（8.2）的分段论证，用 $\nu$ 替代 $\lambda$，不需要把观测本身当作任务。于是按观测强度平均的分布是 $V(0)$ 的律。保留阈值以上的读数以后，分子是对 $g(V(0))\mathbf1_{\{V(0)>b\}}$ 的时间期望，分母是超过阈值的时间概率。因此保留的记录服从 $V(0)\mid V(0)>b$，一般不是原来时间分布；若事件概率恰为一，才不会改变分布。Poisson 时钟不偏向任何时刻，并不意味着读完以后按状态筛选仍无偏。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 题解。** 有 $\rho_H=1/5$、$\rho_L=3/10$，所以 $\rho=1/2$。由式（9.1），
$r_0=\tfrac12(1/5+9/10)=11/20$。依式（9.2），
$$
w_H=(11/20)/(4/5)=11/16,\qquad
w_L=(11/20)/[(4/5)(1/2)]=11/8.
$$
若先到先服务，典型来客的等待就是工作量，这两类都会等 $r_0/(1-\rho)=11/10$（均值）。因此高优先级较先到先服务平均等得短，低优先级相反；服务器有没有工作、服务本身花多少时间都没有被排序改变。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 题解。** 将式（9.2）代入得
$$
\rho_H w_H+\rho_L w_L
  =\frac{r_0[\rho_H(1-\rho)+\rho_L]}{(1-\rho_H)(1-\rho)}
  =\frac{\rho r_0}{1-\rho},
$$
因为 $\rho_H(1-\rho)+\rho_L=\rho(1-\rho_H)$。而练习 9.1 的所有到达按人数计，其均值是
$$
\frac{(1/5)(11/16)+(1/10)(11/8)}{1/5+1/10}=\frac{11}{12}.
$$
不同于先到先服务的 $11/10$。用人数加权是按单位时间来了多少人算；用 $\rho_i=\lambda_i m_i$ 加权则额外给更耗时的类别更重的权，正因为工作量需要以工时而不是人数计数。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 题解。** 稳定仍保证工作量有限，并且在未来有限时间内遇空台，故用非抢占规则的每位来客都将在下一次空台前开始做，等待几乎必然有限。式（9.1）的残余服务占用证明对非负函数成立，不需要有限二阶矩；某一类 $\lambda_i\mathbb E S_i^2=\infty$ 时，$\mathbb E R(0)=\infty$。两类 Poisson 来客依法看见相同的到达前残余服务律（可对截断残余量用 PASTA 再取极限），又都不能中断当前任务，故 $W_i$ 至少是该残余量。于是两类均值均为无穷。不可在无穷均值的方程里进行减法；这里是由可截断的下界直接得出结论。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 题解。** 非抢占时低级任务在 $[0,3)$ 做完，高级任务在 $[3,4)$ 做，后者从到达到开工等了 $2$。中断并恢复的安排中，低级任务在 $[0,1)$ 做一部分，高级任务在 $[1,2)$ 做完，再于 $[2,4)$ 完成低级任务；高级的开工等待为零，低级一开始也没等，但其中有一个单位中断时间。两种安排在 $1$ 到达前的总工作量都是 $2$，到达后都是 $3$，因为一次跳量只由新输入决定。式（9.2）把来客时在服的整段残余看成它必须等待的量，对可中断的高级任务这一步已经不成立。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 题解。** 比较“把类 $1$ 优先”与“把类 $2$ 优先”，记前一种减后一种的两类等待均值差为 $\Delta_1,\Delta_2$。由式（9.2），$\Delta_1<0$；而式（9.3）给 $\rho_1\Delta_1+\rho_2\Delta_2=0$。所以两排序的按人数加权等待之差乘到达总率，等于
$$
\lambda_1\Delta_1+\lambda_2\Delta_2
 =\rho_1\Delta_1\left(\frac1{m_1}-\frac1{m_2}\right).
$$
若 $m_1<m_2$，这个差负，故优先第一类；若 $m_2<m_1$，反之。平均服务时长相等时差为零，即使两类到达率不同。判断只比较了指定的两种固定次序，并未断言在所有可能调度规则中已实现全局最优。

</div>


## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**练习 10.1 解答。** 第一站无内流，所以 $\nu_1=1/2$，它完工全进第二站，故 $\nu_2=1/2$。利用率为 $\rho_1=1/2,\rho_2=1/4$。平稳同时空的概率为 $(1-\rho_1)(1-\rho_2)=3/8$。各边际均值是 $\rho_i/(1-\rho_i)$，故队长和的均值为 $1+1/3=4/3$。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**练习 10.2 解答。** 交通方程为 $\nu_1=1/2+\nu_2/2,\ \nu_2=\nu_1$，所以两站实际访问率均为 $1$。第一站服务率 $9/10<1$，违反必要条件；第一站必须有超过一的忙概率才承载所需访问量，这是不可能的。因此即使外来到达率 $1/2$ 小于每台服务率，网络仍没有平稳概率。被外到率漏掉的是反馈后重复接受的服务。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**练习 10.3 解答。** 对 $i=0,\ldots,k$，平稳联合概率 $\pi(i,k-i)=(1-\rho)^2\rho^k$，不依赖 $i$。将 $k+1$ 项相加得总长概率 $(k+1)(1-\rho)^2\rho^k$。再将任一项除以这总概率，得第一站队长条件于总长 $k$ 时在 $\{0,\ldots,k\}$ 上均匀。原边际的独立性不意味着给定总和之后仍独立。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**练习 10.4 解答。** 代入 $\nu_1=1/5+\nu_2/4,\ \nu_2=3/10+\nu_1/2$，得 $\nu_1=11/35,\ \nu_2=16/35$。两站分别以概率 $1/2,3/4$ 离网，流量分别为 $11/70,12/35$，和是 $(11+24)/70=1/2$。这等于外到总率 $1/5+3/10$，核对 (10.2)。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**练习 10.5 解答。** 当 $\rho_i=1$ 时，非归一化几何权重在每个非负整数上相同，总和发散，因此不存在概率边际。更根本地，任何平稳概率通过有界截断都必须满足完成流量 $b_i=\nu_i$，所以若 $\nu_i=\mu_i$，站 $i$ 的忙概率必须恰为一。不可约使空系统在任何平稳分布下有正概率，因此每站仍会以正概率空闲，矛盾。由此不能用另一个非乘积的稳态躲开这个边界。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**练习 11.1 解答。** 此时 $m_1=1/\mu$，$\lambda_\varepsilon=\mu(1-\varepsilon)$，而 $b(s)=\mu/(\mu+s)$。代入 P–K 公式得
$$
\mathbb E e^{-s W_\varepsilon}
=\frac{\varepsilon(\mu+s)}{\mu-\lambda_\varepsilon+s}
=\varepsilon+(1-\varepsilon)\frac{\mu-\lambda_\varepsilon}{\mu-\lambda_\varepsilon+s}.
$$
所以 $W_\varepsilon$ 零点质量为 $\varepsilon$，其余是率 $\mu\varepsilon$ 的指数分布。乘以 $\varepsilon$ 后，正部分的条件率恰为 $\mu$，零点质量趋零，极限均值为 $1/\mu$。代入 $m_2=2/\mu^2$、$m_1=1/\mu$ 的 $\theta$ 正是这个值。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**练习 11.2 解答。** 对确定性服务，$\theta=m_1/2$，故 $0.9$ 分位数首项是 $m_1\log 10/(2\varepsilon)$；对指数服务，$\theta=m_1$，首项是 $m_1\log 10/\varepsilon$。原因是两者二阶矩分别为 $m_1^2$ 与 $2m_1^2$，而极限尺度用到 $m_2/(2m_1)$，并非只用平均时长。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**练习 11.3 解答。** 由残余尾公式和 Tonelli，$\mathbb E R^2=2\int_0^\infty t\mathbb P(R>t)dt=m_1^{-1}\int_0^\infty x^2\mathbb P(S>x)dx=m_3/(3m_1)$。令 $v_R=\operatorname{Var}R=m_3/(3m_1)-\theta^2$。对 $K_\varepsilon$ 条件化，用条件方差分解，得到 $\operatorname{Var}W_\varepsilon=(\mathbb E K_\varepsilon)v_R+\operatorname{Var}(K_\varepsilon)\theta^2$。几何分布的两项分别为 $(1-\varepsilon)/\varepsilon$、$(1-\varepsilon)/\varepsilon^2$，所以
$$
\operatorname{Var}(\varepsilon W_\varepsilon)=
\varepsilon(1-\varepsilon)v_R+(1-\varepsilon)\theta^2\longrightarrow\theta^2.
$$

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**练习 11.4 解答。** $m_2=\infty$ 给 $\mathbb E R=\infty$。在任意固定 $\rho\in(0,1)$，事件 $K\ge1$ 的概率是 $\rho$，且与 $R_1$ 独立；由于 $W\ge R_1\mathbf1_{\{K\ge1\}}$ 在随机和实现中成立，故 $\mathbb E W=\infty$。这是每个固定负载下的积分发散，不排除几乎处处等待有限；本章的重标发散是当负载变化时，任意固定重标阈值迟早以趋于一的概率被超过。仅从每个均值无穷不能推出后一个结论，需要截断随机和的论证。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**练习 11.5 解答。** 在二阶矩有限条件下，第一问的极限是 $\mathbb P({\rm Exp}(\text{均值 }\theta)>a)=e^{-a/\theta}$。对固定 $M$，任取 $a>0$，充分小的 $\varepsilon$ 都有 $\varepsilon M<a$，故 $\mathbb P(W_\varepsilon\le M)\le\mathbb P(\varepsilon W_\varepsilon\le a)$。右边的极限为 $1-e^{-a/\theta}$，再令 $a\downarrow0$ 得左边趋零。换成固定时间阈值，在重标坐标里的阈值趋于零，所以不能把 $M$ 直接代进重标极限。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**解 12.1。** 在 $[0,1]$ 上 $x$ 斜率为 $-2$，到 $t=1/2$ 刚到零；此后至 $1$，$L_x=2t-1$，反射后为零。到 $t=1$ 时运行最低值为 $-1$。随后 $x$ 在 $[1,2]$ 回升，$L_x=1$，反射后从零升至 $3/2$。在最后一段 $x(t)=1/2-(5/2)(t-2)$，它到 $t=13/5$ 才再次达到记录 $-1$；到此之前 $L_x=1$，之后 $L_x=-x$，反射后再次为零。故 $L_x$ 的节点值为 $(0,1,1,2)$，斜率改变在 $1/2,1,13/5$；$\Gamma x$ 的节点值为 $(1,0,3/2,0)$，斜率改变在 $1/2,1,2,13/5$。若仅连接反射后的节点，在 $t=1/2$ 会得到 $1/2$ 而非零，漏掉了节点之间已经清空并保持空闲的事实。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**解 12.2。** 写 $L=L_x$，并置 $\widetilde x(t)=y(s)+x(s+t)-x(s)$，$\widetilde L(t)=L(s+t)-L(s)$。则 $\widetilde x(0)=y(s)\ge0$、$\widetilde L(0)=0$，而
$$
\widetilde x(t)+\widetilde L(t)=y(s+t).
$$
$\widetilde L$ 非降，只在 $y(s+t)=0$ 处增加，这两个条件从原补偿直接继承。由引理 12.1 的唯一性，$\widetilde L=L_{\widetilde x}$，故 $y(s+t)=\Gamma\widetilde x(t)$，证明了重启公式。不需要知道从零时刻到 $s$ 的具体路径，当前反射值已包含要传递给未来的状态。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**解 12.3。** 两个均值都为 $m=2$。服务偏差是 $\pm1$，间隔偏差是 $\pm3/2$，故由独立性 $\sigma^2=1+9/4=13/4$。改间隔后利用率为 $\rho_\varepsilon=2/(2+\varepsilon)$。同一条插值路径从乘 $\varepsilon$ 变为乘 $1-\rho_\varepsilon$，整体相差常数 $(1-\rho_\varepsilon)/\varepsilon=1/(2+\varepsilon)\to1/2$，不改变时间节点。故新极限是 $\tfrac12\Gamma(w+(\sqrt{13}/2)B-t)$，也可由反射公式的正齐次性写成 $\Gamma(w/2+(\sqrt{13}/4)B-t/2)$。这里 $w$ 仍指原来乘 $\varepsilon$ 时的尺度初值。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**解 12.4。** $Z_k=0$，所以递推每次减 $\varepsilon$，直至截断为零，即 $W_n^{(\varepsilon)}=(W_0^{(\varepsilon)}-n\varepsilon)_+$，节点的重标值为 $(\varepsilon W_0^{(\varepsilon)}-t_n)_+$。曲线 $t\mapsto(\varepsilon W_0^{(\varepsilon)}-t)_+$ 对时间的 Lipschitz 常数不超过一，故它与节点线性插值在每个间隔差至多 $\varepsilon^2$，再用 $\varepsilon W_0^{(\varepsilon)}\to w$ 即得统一收敛。即使 $A_k=S_k$ 的共同分布并非常数，各边缘方差都正，由完全相关，$\operatorname{Var}(S_k-A_k)=0$。驱动项取决于差的方差，不能由边缘方差分别为正推出。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**解 12.5。** 不含初值的插值部分和仍由 Donsker 定理收敛；它在每个 $\varepsilon$ 与 $\varepsilon W_0^{(\varepsilon)}$ 独立。两边边缘弱收敛，所以联合律（乘积律）也收敛到两个极限边缘的乘积。故可取 $U$ 与 $B$ 独立，连续相加得到驱动路径极限 $U+\sigma B(t)-t$。再按 (12.2) 反射，网格插值误差仍由相同的 $\varepsilon\max|Z_k-\varepsilon|$ 控制，与初值无关。所求极限为 $\Gamma(U+\sigma B(t)-t)$，而不是把改变后的初值换成它的期望。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**解 13.1。** 练习 12.3 给 $\sigma^2=13/4$，故 (13.3) 的率 $2/\sigma^2=8/13$、极限均值为 $13/8$，是 $\varepsilon W_\varepsilon^*$ 的极限分布参数。又 $(1-\rho_\varepsilon)/\varepsilon\to1/2$，由 Slutsky 定理，另一种重标等待的极限是在分布上将前一个指数变量乘 $1/2$，因此率变为 $16/13$、极限均值变为 $13/16$。这一步只是缩放一个已经得到的分布，并没有自动证明任一族实际均值也收敛。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**解 13.2。** 这里 $\sigma^2=2$，因而指数鞅的参数是 $\theta=1$。取 $a=b=\log2$，在命题 13.3 的退出公式中得 $p=(1-1/2)/(2-1/2)=1/3$。没有下方障碍时，曾到 $b$ 的概率是 $e^{-b}=1/2$。两个事件不同：在第一种计法中，先到达下界的路径立即被判失败；在第二种计法中，从下界回升后到达上界也成功。数值差 $1/2-1/3=1/6$ 正是后一种额外路径的概率。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**解 13.3。** 固定 $0<c<2/\sigma^2$。有界的 $Z_0$ 允许用一致可控的三阶余项展开指数，且 $\mathbb EZ_0=0$，所以
$$
\mathbb E e^{c\varepsilon(Z_0-\varepsilon)}
=1+\varepsilon^2\big(c^2\sigma^2/2-c\big)+O(\varepsilon^3).
$$
二阶系数为负，充分小 $\varepsilon$ 时满足所求不等式。以 $\theta=c\varepsilon$ 在第六章的指数超鞅界中取等待门槛 $b/\varepsilon$，得 $\mathbb P(\varepsilon W_\varepsilon^*\ge b)\le e^{-cb}$，$b>0$。对 $k=1,2$，由 Tonelli 定理，非负随机变量 $V$ 满足 $\mathbb E V^k=k\int_0^\infty b^{k-1}\mathbb P(V>b)\,\mathrm db$。重标等待依分布趋于连续的指数律，逐点尾概率收敛；统一的指数尾使这两个积分可用支配收敛。因此均值趋于 $\sigma^2/2$、二阶矩趋于 $2(\sigma^2/2)^2$，方差趋于 $(\sigma^2/2)^2$。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**解 13.4。** 用同一条 Brownian 路径构造 $R^x$ 和 $R^{x'}$，由 (12.2) 有 $|R^x(h)-R^{x'}(h)|\le2|x-x'|$。$x'\to x$ 时由 $f$ 连续且有界，支配收敛给 $P_h f(x')\to P_h f(x)$。由重启公式，$R^0(t+h)$ 是从 $R^0(t)$ 反射未来增量；Brownian 的未来增量独立于过去，且具有同分布的增量过程。因此 $\mathbb E f(R^0(t+h))=\mathbb E P_h f(R^0(t))$。当 $t\to\infty$，$R^0(t)$ 与 $R^0(t+h)$ 都弱趋 (13.3) 的指数分布 $\pi$。因为 $P_h f$ 有界连续，可在两边分别取极限，得 $\int f\,\mathrm d\pi=\int P_h f\,\mathrm d\pi$。对任意有界连续 $f$ 都成立，故 $\pi$ 不变。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**解 13.5。** 记 $Z_k=S_k-A_k$、$\varepsilon_\delta=m\delta/(1-\delta)$。将实际净输入加回其漂移，得到居中增量
$$
\widetilde Z_k^{(\delta)}=S_k-A_k/(1-\delta)+\varepsilon_\delta
=Z_k-\frac{\delta}{1-\delta}(A_k-m).
$$
把它们置于同一列基础输入对上。在 $n\le N_\delta=\lceil T/\varepsilon_\delta^2\rceil$ 的窗口内，由 Kolmogorov 最大不等式，重标后两种居中部分和之差超过任意 $\eta>0$ 的概率不超过
$$
\frac{\varepsilon_\delta^2 N_\delta}{\eta^2}\left(\frac{\delta}{1-\delta}\right)^2\operatorname{Var}(A).
$$
这随 $\delta\downarrow0$ 趋零，线性插值上的差也不超过节点最大差。因此实际居中输入与基础输入具有同一个有限窗口扩散极限。漂移项按 $\varepsilon_\delta$ 重标正是 $-t$。此外，$\operatorname{Var}(\widetilde Z_k^{(\delta)})$ 当 $\delta$ 足够小时一致有界；(13.1) 的推导只用了行内独立居中、方差与该行负漂移，把 $\sigma^2$ 换成这个统一界即可继续控制无限时间截断。故 $\varepsilon_\delta W_\delta^*$ 仍有均值参数为 $\sigma^2/2$ 的指数极限，其中
$\sigma^2=\operatorname{Var}(S)+\operatorname{Var}(A)=\operatorname{Var}(S)+m^2=\mathbb E S^2$。
最后 $\delta/\varepsilon_\delta=(1-\delta)/m\to1/m$，所以 $\delta W_\delta^*$ 的指数极限均值为 $\mathbb E S^2/(2m)$，与第十一章的参数吻合。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**练习 14.1 解答。** 此时 $b_1=b_2=1$，$\rho=1/2$，且忙期等于总人数，因为每人恰好消耗一单位服务。总人数和忙期的期望都为 $1/(1-1/2)=2$，$\mathbb EB^2=1/(1-1/2)^3=8$，方差为 $8-2^2=4$。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**练习 14.2 解答。** 指数服务的变换代入定理得
$\beta=\mu/[\mu+u+\lambda(1-\beta)]$，乘开就是正文的二次式。选择小根：$u>0$ 时多项式在 $0,1$ 分别为正、负，$u=0$ 时小根是 $1$，所以都落在允许区间，且分母正。矩公式给
$$
\operatorname{Var}(B)=\frac{2\mu}{(\mu-\lambda)^3}-\frac1{(\mu-\lambda)^2}
=\frac{\mu+\lambda}{(\mu-\lambda)^3}.
$$
同均值的一份指数变量方差为 $(\mu-\lambda)^{-2}$，相差 $2\lambda/(\mu-\lambda)^3>0$。指数服务并不使整个忙期只有一次指数等待。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**练习 14.3 解答。** 给定第一笔服务 $S=s$，没有任何后来订单当且仅当其服务区间没有到达，概率为 $e^{-\lambda s}$。故无条件概率为 $\mathbb E e^{-\lambda S}=\phi(\lambda)$。这一条件概率随 $s$ 减小而增加，因此除非 $S$ 恒定等退化情形，单订单忙期与第一笔服务长度并不独立。至少一个直接孩子出现后，因为每次服务严格为正，整个忙期会超过 $S$；所以「只有初始订单」和 $B=S$ 在此模型中确是同一事件。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**练习 14.4 解答。** 可取 $\Pr(S=k)=C/k^3$，$k=1,2,\ldots$，其中 $C$ 为归一化常数。第一矩由 $\sum k^{-2}$ 有限，第二矩由 $\sum k^{-1}$ 发散。选择 $\lambda=1/(2\mathbb ES)$，负荷为 $1/2$。忙期均值是 $2\mathbb ES<\infty$；但 $B\ge S$，故二阶矩与方差都无限。稳定负荷控制的是期望繁殖数，不会自动增加服务时长的有限矩阶数。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**练习 14.5 解答。** 初始连续做 $w$ 单位工作时新增 $K_w\sim\operatorname{Pois}(\lambda w)$ 个直接孩子，每个子树的服务总量同分布于普通的 $B$。所以
$$
\mathbb E e^{-u B_w}
=e^{-uw}\mathbb E[\beta(u)^{K_w}]
=\exp[-w(u+\lambda(1-\beta(u)))].
$$
直接对总和求期望，$\mathbb EB_w=w+\lambda w\,\mathbb EB=w/(1-\rho)$。初始工作量不是服务分布抽样，但后代的每笔服务仍服从原分布。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**练习 15.1 解答。** 此时 $\rho=1/2,b_1=b_2=1$。固定 $w=2$ 时 $\mathbb E\tau_w=4$，面积由定理为
$(2^2+(1/2)\cdot1\cdot4)/(2\cdot(1/2))=6$。从空开始每次重新开忙的初始量实际上是 $1$，平均周期面积为 $1/[2(1/2)^2]=2$。周期平均长度为 $1/[(1/2)(1/2)]=4$，故长期工作量平均为 $2/4=1/2$。固定的较大初始量与周期里的典型开忙不能互换。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**练习 15.2 解答。** 周期忙时为 $B$、闲时为一个均值 $1/\lambda$ 的等待，所以长期忙比例为
$$
\frac{\mathbb EB}{1/\lambda+\mathbb EB}
=\frac{b_1/(1-\rho)}{1/[\lambda(1-\rho)]}=\lambda b_1=\rho .
$$
周期独立，同样可由强大数律得出比值，且最后不完整周期排除的方法只使用周期长度可积。两项都只依赖第一矩，因此即使二阶矩无限，忙的时间比例仍可这样算出。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**练习 15.3 解答。** 负荷都为 $0.7$。确定时长时 $b_2=1$，平均工作量为 $0.7/[2(0.3)]=7/6$；均值一的指数时长给 $b_2=2$，故为 $7/3$。忙的时间比例都为 $0.7$，因为比例由第一矩决定。等负荷不意味着到达时面对同样的残余工作；更大的服务变异通过第二矩体现为更大的平均积压。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**练习 15.4 解答。** 无到达时 $W(t)=(w-t)_+$，到空前面积为 $\int_0^w(w-t)dt=w^2/2$。保持 $b_1,b_2$ 固定，在定理中令 $\lambda\to0$，有 $\rho\to0$，结果同样趋于 $w^2/2$。当 $\lambda=0$，先前的积压结束后系统永远空，不再有「下一次到达触发的新忙期」，因此以再次开忙建立的周期无须也无法原样定义。此时长期工作量直接为零。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**练习 15.5 解答。** 负荷小于一给 $\mathbb EB=b_1/(1-\rho)<\infty$，空闲期又有有限期望 $1/\lambda$，所以周期平均长度有限。初始订单时长为 $S$ 时，忙期最初 $S$ 时间内工作量至少为 $S-t$，因为后来到达只能增加工作量，且最初的任务在此之前尚未结束。因此忙期面积至少为 $S^2/2$，期望无限。这里不必使用只在有限二阶矩下证明的平方账本期望公式。

</div>

## 第十六章　少一点空闲或多一点波动，要多等多久

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**练习 16.1 解。** $\mathbb EA=1,\mathbb ES=1/2$，故 $d=1/2$。独立的两段方差分别是 $1,1/4$，所以式（16.3）上界为 $(1+1/4)/(2\cdot1/2)=5/4$。服务的二阶矩为 $2/\mu^2=1/2$，指数到达给精确均值 $\mathbb ES^2/(2d)=1/2$。上界多了 $3/4$，说明即使两个指数参数已知，单用一般界也可能偏保守。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**练习 16.2 解。** $R=(W+Z)^-$ 只在 $W=0,Z=-1$ 时为 $1$，否则为零。平稳分布给 $\Pr(W=0)=1-p/q$，且 $W$ 与下一步 $Z$ 独立，所以 $\Pr(R=1)=q-p=d$。因 $Z^2=1$，式（16.2）给 $2d\,\mathbb EW=1-d$，即 $\mathbb EW=p/(q-p)$。几何平稳分布的比值 $p/q$，其均值为 $(p/q)/(1-p/q)=p/(q-p)$，一致。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**练习 16.3 解。** $Z=S-A=-1$ 恒定，故 $d=1,\operatorname{Var}(Z)=0$；平稳等待为零。两者各有方差 $4$，简单相加却得到 $8$。因同对里 $S=A-1$，协方差为 $4$，故真实分子为 $4+4-2\cdot4=0$。即使输入对在不同轮次独立，也不能在一对之内无视相关性。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**练习 16.4 解。** 同分布给 $\mathbb E[\min(B,L)-\min(C,L)]=0$，对每个有限 $L$ 都成立。由于截断为 $1$-Lipschitz，这一差的绝对值不超过可积的 $|B-C|$，且逐点趋于 $B-C$，支配收敛给 $\mathbb E(B-C)=0$。定理中取 $B=(W')^2,C=W^2$；平方恒等式和 $\mathbb EW<\infty$、$\mathbb E Z^2<\infty$ 保证差是可积的。这个步骤避免了把两个可能都为无穷的二阶矩直接相减。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**练习 16.5 解。** 设 $m_A=\mathbb EA=1/\lambda,m_S=\mathbb ES$，故 $d=m_A-m_S>0$。上界为 $(\operatorname{Var}S+m_A^2)/(2d)$，精确均值为 $(\operatorname{Var}S+m_S^2)/(2d)$。两者相减是
$$
\frac{m_A^2-m_S^2}{2(m_A-m_S)}
=\frac{m_A+m_S}{2}.
$$
服务方差在二者中以相同系数出现，因而消掉；这是指数间隔模型的比较，不是对任意到达间隔的误差估计。

</div>

## 第十七章　极长等待的罕见程度由哪一段越界决定

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**练习 17.1 解。** 令 $u=e^{2\theta}$，正根由 $pu+q/u=1$ 给出 $u=q/p>1$（另一个根是 $1$），所以 $\theta_*=\frac12\log(q/p)$。越界必须落在不小于 $x$ 的第一个偶整数 $2\lceil x/2\rceil$，因为正跳只能跨一个格距，故 $O_x=2\lceil x/2\rceil-x$。由式（17.1），$\Pr(W\ge x)=(p/q)^{\lceil x/2\rceil}$。按 $e^{-\theta_*x}$ 归一化后的因子 $e^{-\theta_*(2\lceil x/2\rceil-x)}$ 随门槛的格点相位变化，只有固定相位才固定。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**练习 17.2 解。** $\theta_*=\mu-\lambda=2$。原联合密度为 $3e^{-3s}e^{-a}$，乘 $e^{2(s-a)}$ 后成为 $e^{-s}\,3e^{-3a}$（$s,a\ge0$）。所以新概率下 $S$ 的率为 $1$，$A$ 的率为 $3$，仍独立。给定未越界的过去与当前的 $A$ 后，只是要求 $S$ 超过一个已知的正阈值；超出的部分条件上仍是率 $1$ 的指数。对越界步混合后不改变此律，因此 $\mathbb E_Q e^{-2 O_x}=1/3$，尾为 $\frac13 e^{-2x}$（$x>0$）。尾积分给 $\mathbb EW=\frac13\cdot\frac12=1/6$。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**练习 17.3 解。** 正根式为 $u^2/5+4/(5u)=1$，即 $u^3-5u+4=(u-1)(u^2+u-4)=0$。所需的 $u>1$ 是 $(\sqrt{17}-1)/2$，故 $\theta_*=\log((\sqrt{17}-1)/2)$。整数门槛 $x$ 在越界前至少差一格，向上最多跳两格，所以 $0\le O_x\le1$。式（17.1）给 $e^{-\theta_*(x+1)}\le\Pr(W\ge x)\le e^{-\theta_*x}$，因此相同指数衰减率无需先解完整的平稳等待律。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**练习 17.4 解。** 所有前向部分和均不大于零，且空和为零，所以平稳等待恒为零。因为 $\mathbb EZ<0$，有正概率 $Z<0$；对每个 $\theta>0$，$e^{\theta Z}\le1$ 且有正概率严格小于 $1$，故 $\varphi(\theta)<1$，无正根。命题 17.1 仍给 $0\le e^{-\theta x}$，但在这种情况下，任何正参数的倾斜式都必须另行归一化，不能视为具有所述正漂移的正根概率。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**练习 17.5 解。** $\alpha>2$ 使 $\mathbb ES$ 及 $\mathbb ES^2$ 均有限，且 $Z=S-a$ 有负均值，所以由定理 16.2 得 $\mathbb EW<\infty$。但平稳等待是随机游走的最大值，至少覆盖第一步的正跳，故对足够大 $x$，
$$
\Pr(W>x)\ge\Pr(S-a>x)=(x+a)^{-\alpha}.
$$
任意固定 $C<\infty$、$\theta>0$，都有 $C e^{-\theta x}/(x+a)^{-\alpha}\to0$，所以不能是尾部上界。事实上该服务律的任一正指数矩都发散，这也解释了为何不能套本章的轻尾条件。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**18.1** 母函数 $G(z)=(1-\rho)/(1-\rho z)$，在 $z=1$ 处求一、二阶导数给 $\mathbb EK=\rho/(1-\rho)$ 和 $\mathbb E[K(K-1)]=2\rho^2/(1-\rho)^2$。剩余时长的密度使 $Z_i=0$ 的概率为零；几何和为零当且仅当空组，故概率是 $1-\rho$。这并不要求原服务时长的分布无原子。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**18.2** 尾积分为 $4(1+x/2)^{-1/2}$，令 $x=0$ 得 $\mu=4$，故 $\rho=1/2$。除以 $\mu$ 后剩余尾恰为 $(1+x/2)^{-1/2}$，再乘 $\rho/(1-\rho)=1$，得等待尾渐近等价于这一函数。因为负荷小于一，有平稳等待分布；但这个尾部在正半轴上的积分发散，所以平稳等待的均值无穷。稳定约束只用了服务的一阶矩，不保证等待的一阶矩存在。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**18.3** 该服务尾正则变化指数 $-2$，由定理 18.3，等待尾渐近等价于 $\lambda c\,x^{-1}(\log x)^{-\tau}/(1-\rho)$。对充分大的 $x$ 作换元 $v=\log x$，尾积分的敛散就等同于 $\int^\infty v^{-\tau}\,dv$，故等待均值有限当且仅当 $\tau>1$。当指数落在等待尾可积性的分界 $-1$，不能丢掉慢变的对数因子。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**18.4** 因为两项都非负，$\{\max(Z_1,Z_2)>x\}$ 包含于 $\{Z_1+Z_2>x\}$。题中事件的概率恰是后者减去前者。后者由引理 18.2 为 $2q(x)+o(q(x))$；前者精确等于 $1-(1-q(x))^2=2q(x)-q(x)^2$。相减是 $o(q(x))$，因为 $q(x)\to0$。这只是高门槛渐近，不是说在有限门槛上两项叠加的情况从不出现。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**18.5** 条件于 $K=k$，不越界概率为 $(1-q(x))^k$（空组也适用）。所以
$$
\Pr(M_K>x)=1-G(1-q(x))
=\frac{\rho q(x)}{1-\rho+\rho q(x)}
\sim\frac{\rho}{1-\rho}q(x).
$$
这正是引理 18.2 对随机和的尾部主项；借 $\mu$ 与 $\lambda$ 的关系也得到定理 18.3 中同一个积分系数。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**19.1** 两个尾积分依次为 $I_1(x)=(1+x)^{-1}$、$I_2(x)=\tfrac12(1+x)^{-2}$，所以均值分别是 $1$、$1/2$，总负荷 $3/20$。由命题 19.1，等待尾首项为 $(1/10)/(1-3/20)\cdot(1+x)^{-1}=(2/17)(1+x)^{-1}$。到达中，两类各占一半；越界标签第一类的比例趋向一，因为 $\lambda_2 I_2(x)/[\lambda_1 I_1(x)]\to0$，并非因为它到达更多。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**19.2** 第二类到达份额为 $1/2$。服务均值分别为 $1$ 和 $2$，故剩余段标签第二类的份额为 $2/(1+2)=2/3$。两个尾积分为 $(1+x)^{-1}$ 和 $2(1+x/2)^{-1}$，分别与 $1/x$、$4/x$ 等价。因此给定高门槛唯一越界，第二类标签概率趋向 $4/(1+4)=4/5$。服务均值在第二个比例中出现一次，越界尾的比较则还取决于整个余尾形状。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**19.3** 此时 $\mathbb EK=1$，由定理 19.2，条件极限给 $k\ge1$ 质量 $k/2^{k+1}$，不给零质量。求条件均值要对每个条件质量再乘 $k$；由引理 18.2，对大 $x$，$\Pr(A_k>x)/q(x)\le C k^{1+\beta}$，且 $q(x)/\Pr(W^\sharp>x)$ 有界。因此乘 $k$ 后的条件概率项可以统一控制于常数乘 $k^{2+\beta}/2^{k+1}$，可求和。控制收敛给极限均值 $\mathbb EK^2/\mathbb EK$；由练习 18.1，$\mathbb EK(K-1)=2$，故得 $3$。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**19.4** $S\ge0$ 给 $\Pr(W+S>x)\ge\Pr(W>x)\sim c/x$。对任意 $\varepsilon\in(0,1)$，上界为 $\Pr(W>(1-\varepsilon)x)+\Pr(S>\varepsilon x)$，其中两项分别为 $c/[(1-\varepsilon)x]+o(x^{-1})$ 和 $O(x^{-2})$。乘 $x$ 后取极限上界再令 $\varepsilon\downarrow0$，得到与下界相同的 $c$。整个估计只用了两个尾和并集上界，不需要独立性。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**19.5** 给定 $K=2$，辅助和是两个独立的 $[0,b]$ 均匀变量之和。在边长 $b$ 的正方形中，$z_1+z_2<b$ 对应整块面积的一半，概率为 $1/2$。实际系统里若有两人，一人还有至多 $b$ 的在服余量，另一人尚未开始，带来完整的 $b$，所以原有工作量至少是 $b$，在该条件下掉到 $b$ 以下的概率为零。可见辅助段数的条件含义与实际人数不同，不能因为总工作量分布能表示成几何和就把两者等同。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**20.1** 访问比取 $(1,1)$，权重 $(1,1/2)$。配置 $(2,0),(1,1),(0,2)$ 的未归一化权重为 $1,1/2,1/4$，故 $Z_2=7/4$，概率依次为 $4/7,2/7,1/7$。站一利用率 $6/7$，站二利用率 $3/7$，乘各自服务率后完成吞吐都为 $6/7$；也可由 $Z_1/Z_2=(3/2)/(7/4)$ 验证。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**20.2** $v_i=x_i=1$ 可取，二件任务分给三站有六种配置，故每种概率 $1/6$。$Z_1=3,Z_2=6$，每站的完成率为 $1/2$。比如 $(2,0,0)$ 能以正速率一步转成 $(1,1,0)$；若路线为 $1\to2\to3\to1$，从后一配置不能一步让站二任务回站一，故这对不满足详细平衡。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**20.3** 把 $v$ 乘 $c$ 也把每个 $x_i$ 乘 $c$。总人数为 $N$ 的每个配置权重都恰乘 $c^N$，所以 $Z_N$ 同比例改变而配置概率不动。$Z_{N-1}/Z_N$ 变为以前的 $1/c$ 倍；吞吐公式中的 $v_i$ 同时乘 $c$，两因子抵消。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**20.4** $x=(1,1,1/2)$。若第三站有 $k$ 件，前两站分配余下 $3-k$ 件有 $4-k$ 种，于是 $Z_3=\sum_{k=0}^3(4-k)2^{-k}=49/8$。另有 $Z_1=5/2,Z_2=17/4$。故第三站至少有两件的概率是 $(1/2)^2 (5/2)/(49/8)=5/49$，完成率为 $v_3 Z_2/Z_3=(17/4)/(49/8)=34/49$。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**20.5** 访问比相等，记 $\rho=x_2/x_1=\mu_1/\mu_2<1$。用 $n_1=N-k$ 消掉第一站后，第二站 $k$ 的相对权重为 $\rho^k$，故概率为 $(1-\rho)\rho^k/(1-\rho^{N+1})$（$0\le k\le N$）。极限是从零开始的几何分布。较慢站只在 $k=N$ 时空闲，该概率趋零，故吞吐率 $\mu_1P(n_1>0)\to\mu_1$。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**21.1** 从 $L_i(0)=0$ 起，$N=1$ 时 $R=(1,1/2)$，公共吞吐率 $1/(1+1/2)=2/3$，$L=(2/3,1/3)$。下一层 $R_1=1+2/3=5/3$，$R_2=(1+1/3)/2=2/3$，公共吞吐率 $2/(5/3+2/3)=6/7$。因此 $L=(10/7,4/7)$，相加为二。这与全配置求和得到的值相符。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**21.2** 到达第三站时把新到任务先去掉，唯一剩余任务服从 $\pi_1$。三个站同访问比、同服务率，所以该任务在三个站的概率各为 $1/3$。但新任务的来源不是均匀的：路线是单向循环，第三站的唯一前驱是第二站，故新任务确定来自第二站。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**21.3** 权重为 $(1,1/2,1/4)$，第一站是唯一瓶颈。第二、三站的极限几何均值分别为 $(1/2)/(1-1/2)=1$、$(1/4)/(1-1/4)=1/3$。因此 $L_1(N)=N-4/3+o(1)$。公共吞吐尺度趋于 $1/x_1=1$，三个访问比都为一，故三个站的完成率同时趋于一；快站没有用满，不会各自达到其服务上限。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**21.4** 两站权重相同，所有 $(k,N-k)$ 配置等权，$k$ 在 $\{0,\ldots,N\}$ 上均匀。每站利用率为 $N/(N+1)$，完成率为 $\mu N/(N+1)$；两个平均队长都为 $N/2$。因此虽然二者都趋向满负荷，积压没有集中到唯一的站：对称性迫使平均分担。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**21.5** 任意时钟时刻，二件配置 $(2,0),(1,1),(0,2)$ 对应概率 $4/7,2/7,1/7$，所以站二非空概率为 $3/7$。给定到达站二的事件，来源是站一，从站一去掉正在到达的那件以后，另一件任务服从 $\pi_1$，在站二的概率为 $(1/2)/(1+1/2)=1/3$。也可直接对站一非空的前两种配置按站一完成速率加权，求得 $(2/7)/(6/7)=1/3$。事件时刻和时钟时刻的观察不同。

</div>

## 第二十二章　不用排队时，占用数为什么还有记忆

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**22.1** $\rho=2\cdot3=6$，平稳占用为 $\operatorname{Pois}(6)$。时差一时，共享区只包含还能运行一单位的任务，其均值和协方差都是 $b(1)=2(3-1)=4$。空启动到时刻一时，过去的一单位内没有任务来得及结束，故占用为 $\operatorname{Pois}(2)$。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**22.2** 这里 $\rho=3/2$，$b(h)=\rho e^{-2h}=3/4$。给定 $N(0)=4$，共享任务数服从 $\operatorname{Bin}(4,1/2)$，新加入的在场任务数服从 $\operatorname{Pois}(3/4)$，二者条件独立。它们的和均值为 $4/2+3/4=11/4$，方差为 $4(1/2)(1/2)+3/4=7/4$。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**22.3** $\mathbb ES=2$。时点抽样使两类时长的概率按长度乘权，所以时长一、三的概率分别为 $(1/2)\cdot1/2=1/4$、$(1/2)\cdot3/2=3/4$。年龄与剩余同时超过界的概率为
$$
\frac{\mathbb E(S-1-1/2)_+}{2}
=\frac{(1/2)(3-3/2)}{2}=\frac38 .
$$
也可核对：只有三单位类可满足事件，而它的年龄必须落在 $(1,5/2)$，在 $[0,3]$ 中所占比例为 $1/2$；故总概率 $(3/4)(1/2)=3/8$。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**22.4** $b(d)=0$，所以 $N(d)$ 与 $N(0)$ 独立，条件律仍为 $\operatorname{Pois}(\rho)$，其中 $\rho=\lambda d$。半段跨度的存续比例却为 $1/2$。先从零出发一段，得到 $\operatorname{Pois}(\rho/2)$；若把过程当成 Markov，第二段会将该数按概率 $1/2$ 分裂，留下 $\operatorname{Pois}(\rho/4)$，并添独立的 $\operatorname{Pois}(\rho/2)$。结果是 $\operatorname{Pois}(3\rho/4)$，与真值不同。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**22.5** 对有限长度时间集 $B$，离开计数是标记 Poisson 在 $\{(u,s):u+s\in B\}$ 的点数，强度为 $\lambda\int |B-s|\,G(ds)=\lambda|B|$。不相交的时间集具有不相交的原像，因此各计数独立，给出强度 $\lambda$ 的 Poisson 过程。若服务恒为一，区间 $(1,2]$ 的离开数恰是 $(0,1]$ 的到达数。这个共同随机变量非退化，所以两个过程不独立。

</div>

## 第二十三章　没有等待区的服务台，挡回比例取决于什么

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**23.1** $\rho=2$；人数 $0,1,2$ 的未归一权重依次为 $1,2,2$，故平稳概率为 $1/5,2/5,2/5$。拒绝概率为 $2/5$，接纳强度是 $\lambda(1-2/5)=6/5$。即使服务不是指数分布，这三个结果也不变。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**23.2** 两个阶段的载荷均为 $a_1=3/2$，总载荷 $\rho=3$。阶段向量 $(1,1)$ 的未归一权重为 $(3/2)^2=9/4$，归一常数为 $1+3+3^2/2=17/2$，故所求概率是 $9/34$。给定人数后，各阶段各占一半；第一阶段开始处的剩余两段，总均值为一，第二阶段的剩余只有一段，均值为 $1/2$。无记忆性使同样的均值适用于阶段中途，所以混合剩余均值为 $3/4$。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**23.3** 两种服务的均值都是二，因此 $\rho=2$，均有 $B_1(2)=2/(1+2)=2/3$。确定时长二的剩余律在 $[0,2]$ 上均匀，故 $\Pr(R>1)=1/2$。均值二的指数服务剩余律不变，故尾概率为 $e^{-1/2}$。相同的拒绝概率没有让剩余时间也变成同一分布。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**23.4** 设 $Z_c=\sum_{j=0}^c\rho^j/j!$，则 $Z_c/Z_{c-1}=1+(\rho/c) B_{c-1}$，同时 $(\rho^c/c!)/Z_{c-1}=(\rho/c) B_{c-1}$。相除得到所求递推。依次代入 $\rho=3$ 得 $B_1=3/4,\ B_2=9/17,\ B_3=9/26$。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**23.5** 令 $Z_c$ 如上一题，则
$$
\mathbb EN=\frac{\sum_{k=1}^c k\rho^k/k!}{Z_c}
=\rho\,\frac{Z_{c-1}}{Z_c}=\rho(1-B_c).
$$
这里 $\rho=\lambda\mathbb ES$，所以也等于接纳强度 $\lambda(1-B_c)$ 乘以平均服务时长。接纳看的是到达前是否有空位，独立的本次服务标记尚未影响这一决策；因此给定被接纳，它的服务时长分布仍为 $G$。长度偏倚发生在“随机时点抽一件活跃任务”，不是在“随机抽一件刚被接纳的任务”。

</div>


## 第二十四章

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

过去窗口的平均离开数为 $(1/2)\cdot2=1$。由定理 24.2，给定 $Q(t)=3$ 后的计数仍为 $\operatorname{Pois}(1)$，恰离开两人的概率为 $e^{-1}/2$。几何平稳质量给 $\mathbb P\{Q(t)=3\}=(1-1/2)(1/2)^3=1/16$。因此联合概率为 $e^{-1}/32$。这里因为终点是队长观测时刻，才能使用关于过去输出的独立性。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

一次外到才能让空队变忙，之后至少再需要一次潜在服务响铃。总时钟在 $[0,h]$ 恰响两次的概率为 $e^{-(\lambda+\mu)h}((\lambda+\mu)h)^2/2$；两次顺序为先外到、后服务的条件概率为 $\lambda\mu/(\lambda+\mu)^2$。三次及以上响铃对事件的贡献是 $O(h^3)$，故首次离开时间 $T_1$ 满足 $\mathbb P(T_1\le h)=\lambda\mu h^2/2+O(h^3)$。而速率 $\lambda$ 的 Poisson 流有 $\mathbb P(T_1\le h)=1-e^{-\lambda h}=\lambda h+O(h^2)$，一次阶系数已经不同。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

令 $E_h$ 表示未来短窗有离开。由平稳 Burke 输出，$\mathbb P(E_h)=1-e^{-\lambda h}=\lambda h+O(h^2)$；由命题 24.3，$\mathbb P(E_h,Q(t)>0)=\rho(\mu h+O(h^2))$，其余项可使用统一的二次阶上界。两式相除的极限为 $\rho\mu/\lambda=1$。换成 $t$ 前窗口，其离开历史与 $Q(t)$ 独立，所以对每个 $h>0$，有离开时当前繁忙的概率仍是 $\rho<1$。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

$\{A_t>h\}$ 等价于过去长度 $h$ 内无离开，确定端点无事件几乎必然成立。条件于当前空队，由 (24.2) 得尾概率 $e^{-\lambda h}$；积分得到期望 $1/\lambda$。从空态正向等首次离开，需先等一段均值 $1/\lambda$ 的外到时间。首位到达后在首次实际服务完成以前不会空队；独立服务时钟在该到达时刻之后的首次响铃平均需 $1/\mu$，因此正向等待均值是 $1/\lambda+1/\mu$。两者并不因队长链可逆而相等，因为倒放交换了到达和离开。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

整体平移任意实数 $a$，等价于把 $U$ 换成 $(U+a)\bmod1$；该值仍在 $[0,1)$ 均匀，所以点过程平稳。对长度一的任一半开窗点数恒为一，平稳性与均值可加性给平均率一（也可把 $\sum_k\mathbf1_{\{U+k\in I\}}$ 对 $U$ 积分，得到 $|I|$）。在 $[0,1/2)$ 和 $[1/2,1)$ 的两个计数各是参数 $1/2$ 的 Bernoulli 随机变量，且和恒为一；联合同时取一的概率为零，独立时应为 $1/4$。所以即使过程平稳且平均率正确，也不够推出 Burke 的 Poisson 输出；还须控制各窗联合分布。

</div>

## 第二十五章

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

交通方程为 $\nu_1=1/5+\nu_2/4$、$\nu_2=3/10+\nu_1/2$。消元得 $\nu_1=11/35$、$\nu_2=16/35$，都小于服务率 $1$。反向外到率是 $\nu_1/2=11/70$、$3\nu_2/4=12/35$。用 (25.1)，反向从站一转往站二的概率为 $(16/35)(1/4)/(11/35)=4/11$，从站二转往站一的概率为 $(11/35)(1/2)/(16/35)=11/32$。反向离网概率分别为 $7/11$、$21/32$。每行合计为一，反向外到率之和为 $1/2$，与原总外到率一致。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

正向为「外部 $\to1\to2\to$ 外部」，所以 $\nu_1=\nu_2=\lambda$，正向离网只发生在站二，率为 $\lambda$。用 (25.1) 可得反向为「外部 $\to2\to1\to$ 外部」且两站服务率仍为原来的 $\mu_1,\mu_2$。正向外出只有站二的一个 Poisson 流，率为反向外部进站二的速率 $\lambda$。两条突变路径的方向不同，例如正向外到站一，但反向没有这类外到；队长路径并不可逆。乘积稳态只管一个时刻的队长分布，不能改变事件的时间方向。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

观察的是过去，因此给定两站此刻各有三人不改变两条出口的联合分布。根据练习 25.1，它们在长度 $2$ 的窗口内分别是均值 $11/35$、$24/35$ 的独立 Poisson 计数，总数为均值一的 Poisson 变量。恰离网一次的概率为 $e^{-1}$。恰一次且出自第一站的联合概率为 $(11/35)e^{-1}$，再相除给 $11/35$。这恰是第一站出口率占总出口率的比例。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

潜在离网率和反馈率都为 $1$，所以有效队长链的忙概率为 $(1/2)/1=1/2$。由平稳性 $\mathbb E B_s=s/2$，在给定路径时反馈次数的均值为 $\mu rB_s=B_s$，从而无条件反馈均值为 $s/2$。外出计数由单站 Burke 定理得 $\operatorname{Pois}(s/2)$。对任意 $s>0$，忙时长度既有正概率为零也有正概率为 $s$，故其方差严格为正；反馈次数的方差为 $s/2+\operatorname{Var}(B_s)>s/2$，虽与外出均值相同却不是同一种分布。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

可逆等价于原跳率与 (25.2) 的反向跳率相同。从 $n$ 到 $n+e_i$ 可以比较外到率，得到 $\lambda_i=\nu_i p_{i0}$；对 $n_i>0$ 的状态，从 $n$ 到 $n-e_i+e_j$ 的事件只能来自 $i\to j$，比较 $\mu_i p_{ij}$ 与 $\mu_i\nu_jp_{ji}/\nu_i$，得到内部通量对称条件。反过来，第一组条件还给 $\lambda_i/\nu_i=p_{i0}$，第二组给 $p_{ij}^*=p_{ij}$；服务率本来未变，所以全部反向速率与原率相同。统一时钟写法保证同一生成元对应同一路径律，故平稳链可逆。

</div>

## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**练习 26.1 解答。** 负载比例为 $\rho_1=1/5$、$\rho_2=2/5$，合计 $3/5$。由 (26.2)，恰有一件一类和一件二类的概率为 $(2/5)\cdot2\cdot(1/5)(2/5)=8/125$。两类平均逗留分别为 $1/(2/5)=5/2$ 与 $4/(2/5)=10$。新到的类别比例是 $(2/3,1/3)$，而给定系统总人数，任一抽取的类别标签概率是 $(1/3,2/3)$。第二类输入件数少，仍因工时长而占了更多在服务名额。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**练习 26.2 解答。** 给定非空、从系统中均匀选择一个在服任务，两个阶段各占一半，因为各自的阶段权重 $\lambda/\mu$ 相同。若当前在第一段，尚余两段同率独立指数工时；若已在第二段，只余一段。因此尾函数是 $(e^{-x}(1+x)+e^{-x})/2=e^{-x}(1+x/2)$，均值为 $(2+1)/2=3/2$。这个数不是新到工时均值的二分之一；它是 $\mathbb EB^2/(2\mathbb EB)=6/4$。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**练习 26.3 解答。** 当共同进度刚到 $v=1/2$，总处理量是 $3/2$，剩下长度 $1/2$ 的时间两件平分，每件再消耗 $1/4$。所以共同进度 $v=3/4$，余量为 $(0,3/4,9/4)$。代回可核对应消耗 $1/2+3/4+3/4=2$。第一件离开后两件各得 $1/2$ 的速度，而不是原来的 $1/3$；若从头到尾固定三件同时服务就会算错。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**练习 26.4 解答。** 尾积分给 $\mathbb EB=1+\int_1^\infty x^{-3/2}\,dx=3$，但 $\mathbb EB^2=\infty$。所以 $\rho=1/2$、$\mathbb EN=\rho/(1-\rho)=1$，由 Little 或 (26.5) 得 $\mathbb ET=6$。对任一余量，$\mathbb EB^{\mathrm e}=\mathbb EB^2/(2\mathbb EB)=\infty$，这是对 (26.1) 积分再用 Tonelli 的结果。至少一人在系统内的概率是 $1/2$，且条件于恰一人时其余量仍为 $B^{\mathrm e}$，故平稳总余量的期望为无穷。有限的平均件数和平均逗留不排除少见的长工作把工作量均值拉到无穷。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**练习 26.5 解答。** 令 $p_j=\rho_j/\rho$。给定 $N$，多项计数有条件协方差 $-Np_ip_j$ 和条件均值 $Np_i,Np_j$。全协方差给
$$
\operatorname{Cov}(N_i,N_j)=p_ip_j(\operatorname{Var}N-\mathbb EN)=\frac{\rho_i\rho_j}{(1-\rho)^2}>0.
$$
同一个固定的总数下，多一件 $i$ 类就少了给别类的一个位置；随机总数可以同时让所有类增多，这一项在几何总数下更大。

</div>

## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**练习 27.1 解答。** $\rho_1=1/5,\rho_2=2/5$。非抢占的在服剩余均值是 $( (1/5)1^2+(1/10)4^2)/2=9/10$；第九章给等待 $9/8,45/16$，各加 $1,4$，得逗留 $17/8,109/16$。在抢占方式，$R_{\le1}=1/10$、$R_{\le2}=9/10$，(27.4) 给 $9/8,125/16$。第一类少 $1$，第二类多 $1$，但高低类的到达比例是 $2:1$。按到达人数混合，非抢占为 $59/16$，抢占为 $161/48$，恰少 $1/3$；不加权相加等同于把两类人数假作一样多。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**练习 27.2 解答。** $\beta(q)=1/(1+q)$，令 $q-(1/5)q/(1+q)=3/10$，得 $q^2+\tfrac12 q-\tfrac3{10}=0$。所以 $\kappa=(\sqrt{145}-5)/20$，另一根负且不属于所证的非负逆函数域。所求为 $\exp[-(\sqrt{145}-5)/10]\approx0.495$。式 (27.2) 把实际时间的变换参数 $s$ 换成净工时的 $\kappa$，直接用 $e^{-2s}$ 相当于忽略高级到达。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**练习 27.3 解答。** 抢占续做时第一类的 $R_{\le1}$ 有限，故其平均逗留有限；第二类面对包括自身类别的积压，$R_{\le2}=\infty$，故平均逗留无穷。非抢占时两类在到达时都可能碰上正在服务的第二类，平均剩余 $(1/2)\lambda_2\mathbb EB_2^2$ 已无穷，平均等待都至少这么大。等分服务时 (26.5) 只用正的一阶工时矩和 $\rho<1$，所以两类平均逗留都有限。稳定性让等待几乎处处有限，但不保证期望，这里三种方式的差别不在于空闲率。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**练习 27.4 解答。** 更高级负载为 $(1/4)2=1/2$，二阶输入率为 $(1/4)4=1$。由 (27.5) 得 $\mathbb E\tau(3)=3/(1/2)=6$，方差为 $3/(1/2)^3=24$。清空恰在第 $3$ 单位时发生，当且仅当这以前不来高级任务，概率 $e^{-3/4}$。每个高级到达都新增恰好两单位工时，所以可能值为 $3+2m$（$m=0,1,\ldots$）；例如恰有 $m$ 件都在第一单位到达，直到 $3+2m$ 再无到达，便在这个时间清空，该事件有正概率。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**练习 27.5 解答。** 逗留恰为 $x$ 意味着服务器在这段期间没有做任何一笔正的其他工时。依 (27.1)，这恰等价于到达前 $V_{\le k}=0$，且接下来长度 $x$ 的区间没有更高级到达。前者由 PASTA 与相应工作量空态概率给出 $1-r_{\le k}$，后者由叠加 Poisson 给出 $e^{-\Lambda_{<k}x}$，两者独立。低优先级工作可在此前已做到一半；它在标记者服务时被搁置，既不是 $V_{\le k}$ 的一部分，也不阻止标记者恰用 $x$ 完成。

</div>

## 第二十八章

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

在 $\beta=1$ 时，$C(1)=\phi(1)/(\phi(1)+\Phi(1))\simeq0.2234$。等待的正部分尾以速率 $\mu\beta=1$ 衰减，所以 $\Pr(\sqrt{s}W_s>1)$ 的极限为 $C(1)e^{-1}\simeq0.0822$。前一个数字表示一到达就不能进服务的比例，后一个还要求在平方根缩放时间上超过一，两者不是同一事件。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

提供负荷 $R=2$，利用率为 $2/3$。未全忙人数 $0,1,2$ 的权重和为 $1+2+2=5$，全忙区权重和为 $(2^3/3!)/(1-2/3)=4$，故 $C_s=4/9$。$W_s=0$ 的质量为 $5/9$；在正半轴的尾概率为 $(4/9)e^{-t}$，因为等候时的指数参数是 $s\mu-\lambda_s=1$。其均值为 $4/9$。总逗留还要加自己一份速率一的服务时间，所以总逗留均值另为 $13/9$。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

同样的中心极限与 Stirling 展开仍给 $\Pr(B_s\le s-1)\to\Phi(0)=1/2$、$\sqrt{s}\Pr(B_s=s)\to\phi(0)>0$。因此 (28.1) 中括号内多出的一项是
$$
\beta_s\,\frac{\Pr(B_s\le s-1)}{\sqrt{s}\Pr(B_s=s)}\longrightarrow0,
$$
故 $C_s\to1$。在每个有限 $s$，系统仍有稳定的等待律；但 $\Pr(\sqrt{s}W_s>t)=C_s e^{-\mu\beta_s t}\to1$。也就是说缩放成 $\sqrt{s}$ 后的等待逸向无穷，不能把 $\beta=0$ 代入正参数的指数分布并当作有限极限。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

给定全忙，$N_s-s$ 的几何均值是 $\rho_s/(1-\rho_s)$，所以 $\mathbb E(N_s-s)^+=C_s\rho_s/(1-\rho_s)$。稳态的平均到达率等于平均完成率 $\mu\mathbb E(N_s\wedge s)$（稳定时人数的几何尾可积，且计数的速率有界）。因此 $\mathbb E(s-N_s)^+=s-\lambda_s/\mu=s-R_s$。除以 $\sqrt{s}$ 后，正侧均值趋于 $C(\beta)/\beta$，负侧趋于 $\beta$。这里是有限样本公式直接收敛，不是只凭人数分布的弱收敛就准许对无界函数取期望。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

在 $\beta>0$ 上，$\beta\Phi(\beta)/\phi(\beta)$ 严格递增且连续，从零走向无穷，故 $C(\beta)$ 连续严格递减并覆盖 $(0,1)$。每个 $\alpha$ 因而唯一确定正的 $\beta$。配员满足 $s-R=\beta\sqrt R+e_R$，其中 $0\le e_R<1$。因为 $s/R\to1$，有
$$
(s-R)/\sqrt{s}=\beta\sqrt{R/s}+e_R/\sqrt{s}\longrightarrow\beta.
$$
足够大时 $\lambda=R\mu<s\mu$，所以定理 28.2 适用并给 $C_s\to\alpha$；取整只改变一个有界误差，不改平方根项。

</div>

## 第二十九章

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

记 $h=s^{-1/2}$，则在格点 $x$，出生率为 $\lambda_s$、死亡率为 $d_s(x)=\mu(s-\sqrt{s}x^-)$。生成元是
$$
\mathcal L_s f(x)=\lambda_s[f(x+h)-f(x)]+d_s(x)[f(x-h)-f(x)].
$$
在固定紧集上展开，$f'$ 的系数为 $h(\lambda_s-d_s)=\mu(-\beta_s+x^-)$，$f''$ 的系数为 $h^2(\lambda_s+d_s)/2=\mu-\mu(\beta_s+x^-)/(2\sqrt{s})$。这两项一致趋于所求系数；余项由 $O(h^3)(\lambda_s+d_s)=O(s^{-1/2})$ 一致控制。固定紧集在 $s$ 足够大时不碰最左格点 $-\sqrt{s}$，没有额外截断项。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

正侧未归一的积分为 $1/\beta$。负侧配方为 $e^{\beta^2/2}e^{-(x+\beta)^2/2}$，积分为 $\sqrt{2\pi}e^{\beta^2/2}\Phi(\beta)=\Phi(\beta)/\phi(\beta)$。两块积分相加取倒数就是 $A_\beta$，正侧质量为
$$
A_\beta/\beta
=\left(1+\beta\frac{\Phi(\beta)}{\phi(\beta)}\right)^{-1}=C(\beta).
$$
用该质量除正侧密度，得到条件密度 $\beta e^{-\beta x}$（$x>0$），即速率 $\beta$ 的指数分布。归一系数体现的是两侧看似不同形状间的共同高度。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

由 $p_\beta'=(-\beta+x^-)p_\beta$，对全实轴积分，左边为 $p_\beta(+\infty)-p_\beta(-\infty)=0$。所以 $\mathbb E X^-=\beta$。正侧质量为 $C(\beta)$，其中的条件指数均值为 $1/\beta$，故 $\mathbb E X^+=C(\beta)/\beta$。这两值恰与练习 28.4 的两条精确有限系统均值之极限一致；负侧这里数的是缩放空闲台数，正侧数的是缩放等候人数。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

由 (29.2)，
$$
\sup_{t\le T}|H_s(t)/s-\mu t|
\le \frac{\mu T}{\sqrt{s}}\,\sup_{t\le T}|X_s(t)|.
$$
每个有限 $s$ 的到达补偿计数与完成补偿计数，除以 $\sqrt{s}$ 后的预报二次变差分别为 $\lambda_s t/s$、$H_s(t)/s$。到达率除以 $s$ 有界，且服务台数至多 $s$ 给 $H_s(t)/s\le\mu t$。因此两鞅的上确界均由 Doob 不等式作统一概率控制，结合紧的初值与 (29.1) 中至多线性增长的漂移，Gronwall 给整个 $X_s$ 上确界紧。乘前面的 $1/\sqrt{s}$ 就使随机时标误差一致趋于零。这里用的是概率尺度上的控制，不必先知道任何平稳密度。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

在两侧用 $bp_\beta=\mu p_\beta'$，有 $(\mathcal L g)p_\beta=\mu(p_\beta g')'$。分别在 $(-\infty,0)$、$(0,\infty)$ 对 $f$ 分部积分，两个无穷端点因紧支撑不给贡献。零点边界项分别为 $\mu f(0)g'(0)p_\beta(0^-)$ 与 $-\mu f(0)g'(0)p_\beta(0^+)$，由密度连续而相消。剩下
$$
\int f\,\mathcal L g\,p_\beta=-\mu\int f'g'p_\beta .
$$
它关于 $f,g$ 对称，取 $f=g$ 时非正；零点没有额外 Dirichlet 能量或质量。

</div>


## 第三十章

[返回本章](30_erlang_a_stationarity_and_tagged_abandonment.md)

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

$\theta=\mu=1$ 给 $d_n=n$，故 $\pi$ 是 $\operatorname{Pois}(4)$。等待概率为 $\Pr(N\ge2)=1-5e^{-4}$。忙服务台数均值为 $2-2\pi_0-\pi_1=2-6e^{-4}$，由服务流守恒，
$$
 p_{\rm ab}=1-(2-6e^{-4})/4=\tfrac12+\tfrac32e^{-4}.
$$
$\theta=1$，所以所有到达者的平均等待时间也是 $\tfrac12+\tfrac32e^{-4}$。两种概率一个含所有等待者，另一个只含最终退出者，不应相等。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

此时 $s\mu=6$、$k=2$，成功概率为 $6/[6+(2+1)3]=2/5$，因此无条件平均等待为 $(1-2/5)/3=1/5$。已知得到服务时，三段条件时钟速率为 $15,12,9$，平均等待是 $1/15+1/12+1/9=47/180$。无条件平均包括在较早阶段放弃的人，所以它与完成全部三段所需的平均不一样。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

平稳权重每格为正，故 $0<\Pr(N\ge s)<1$（有状态 $s$ 也有状态零）。在 $s+k$ 时，标记顾客有严格介于零和一之间的放弃概率；在 $n<s$ 放弃概率为零。按 $\pi$ 取平均给 $0<p_{\rm ab}<\Pr(N\ge s)$。给定发生等待，所求概率为 $p_{\rm ab}/\Pr(N\ge s)$，或写成对截断平稳权重归一后、逐格放弃概率的平均。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

对 $0\le n\le s$，未归一权重恒为 $(\lambda/\mu)^n/n!$。其余满足 $w_{s+\ell}\le w_s(\lambda/\theta)^\ell/\ell!$，故总尾权重至多 $w_s(e^{\lambda/\theta}-1)\to0$。因此归一化后得到 Erlang B 的满员截断律，记其 $s$ 格质量为 $b_s$。等待概率 $\Pr(N\ge s)\to b_s$；放弃概率至少为 $\pi_s\theta/(s\mu+\theta)\to b_s$，又不超过等待概率，故也趋于 $b_s$。严格正耐心时顾客通常经历一点等待后离开，极限才与拒绝入内的阻塞比例相同。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

任意固定 $\ell$ 都有 $w_{s+\ell}\to w_s(\lambda/(s\mu))^\ell$，而 $\lambda/(s\mu)\ge1$，故这些极限权重的总和发散。给任意大常数 $A$，先选足够大的固定前缀使其极限总和超过 $A$，再令 $\theta$ 小可使真实总和也超过 $A$。于是归一分母趋无穷；任一固定 $K$ 的有限权重和有有限极限，所以 $\Pr(N\le K)\to0$。$\theta=0$ 时尾比率不小于一，所谓平稳归一式并无有限分母。

</div>

## 第三十一章

[返回本章](31_erlang_a_qed_stationary_limit_and_abandonment_scale.md)

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

$\theta=\mu$ 时 $d_n=\mu n$，$N_s\sim\operatorname{Pois}(s-\beta\sqrt s)$。中心化方差除以 $s$ 后趋于一；也可直接看固定 $t$ 下 $Z_s$ 的对数矩母函数：
$$
 (s-\beta\sqrt s)(e^{t/\sqrt s}-1)-t\sqrt s
 \longrightarrow -\beta t+t^2/2.
$$
因此 $Z_s\Rightarrow N(-\beta,1)$。代入本章密度的 $\delta=1$，两侧都正比于 $e^{-\beta x-x^2/2}=e^{\beta^2/2}e^{-(x+\beta)^2/2}$，是同一个正态分布；延迟概率极限为 $\Pr(Z>0)=1-\Phi(\beta)$，其中 $\Phi$ 是标准正态分布函数。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

左积分为 $\sqrt{\pi/2}$，右积分换元 $y=2x$ 后为 $\sqrt{\pi/2}/2$。故 $C_0=(2/3)\sqrt{2/\pi}$，右侧概率为 $1/3$。又 $E Z^+=C_0\int_0^\infty x e^{-2x^2}\,dx=C_0/4$，所以放弃概率的缩放极限是 $\delta E Z^+=C_0$。名义负荷虽等于服务容量，右侧下降却比左侧快，因此延迟概率不等于一半。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

对数密度的导数在左侧为 $-\beta-x$，右侧为 $-\beta-\delta x$，在零连续，且处处严格递减。若 $\beta<0$，它在零为正、于正侧 $x=-\beta/\delta$ 过零，因此众数唯一且在队列一侧。若 $\beta=0$，众数为零；若 $\beta>0$，过零发生在负侧 $x=-\beta$，众数也就在那里。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

若 $\beta>0$，右半轴的未归一权重由 $e^{-\beta x}$ 控制，故右积分趋于 $1/\beta$，左半轴不变。极限密度左侧为 $e^{-\beta x-x^2/2}$、右侧为 $e^{-\beta x}$，共用归一常数 $\big[\int_{-\infty}^0 e^{-\beta x-x^2/2}dx+1/\beta\big]^{-1}$。若 $\beta\le0$，右半轴权重随 $\delta\downarrow0$ 单调趋于不可积的 $e^{-\beta x}$，故归一分母趋无穷。任一有界区间上权重积分有界，归一质量趋零，因此不紧。这是已经形成的极限密度族的陈述，不是两个极限次序可交换。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

在 $x>0$，有 $f_\beta'(x)=(-\beta-\delta x)f_\beta(x)$，所以从零到无穷积分、用 $f_\beta(\infty)=0$，得 $-C_\beta=-\beta\Pr(Z>0)-\delta E Z^+$。移项即所求。$\beta=0$ 时得到 $\delta E Z^+=C_0$，与练习 31.2 一致；若 $\beta<0$，右式为 $C_\beta+|\beta|\Pr(Z>0)>0$。

</div>

## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

平稳相位为 $(3/5,2/5)$，各相位的净流量为 $(-2,1)$，所以 $d=-4/5$。方程首行 $2(h_2-h_1)=-4/5+2=6/5$ 得 $h_2=3/5$；代第二行有 $3(h_1-h_2)=-9/5=d-1$。可用 $c=0$。从层 $6$ 到 $3$ 的均值界是 $(6-3+3/5)/(4/5)=9/2$，单位与原速率的时间单位相同。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

旧净平均差为 $17/5-13/5=4/5$。由空队账本得 $(4/5)/4=1/5\le \pi\{N=0\}\le(4/5)/3=4/15$。新服务率为常数，可直接把它从等式左侧提出：$(7/2)\pi\{N=0\}=7/2-13/5=9/10$，故新空队概率为 $9/35$。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

新平均服务率为 $(3/5)3+(2/5)2=13/5$，与平均到达率相同。若平稳概率存在，对 $\min(n,K)$ 的有界生成元取平稳期望后令 $K\to\infty$，得 $3\pi_{0,1}+2\pi_{0,2}=0$，和不可约链的空态有正质量矛盾。不能将未证可积的 $N$ 直接代入「平稳时起末期望相减为零」：这可能是 $\infty-\infty$，并不是零。本解也没有据此断言临界链属于零常返还是暂留。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

令 $z=e^s>1$，则 $\kappa(s)=(z-1)(\lambda-\mu/z)$；在且仅在 $1<z<\mu/\lambda$ 时为负。稳态的质量为 $(1-\rho)\rho^n$，$\rho=\lambda/\mu$。其指数矩由几何级数给出，恰在 $s<\log(\mu/\lambda)$ 有限；端点每项大小不变，因而发散。一般相位定理只使用零点附近的符号，本例多算出了全部区间。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

因为 $\alpha(uG)=0$ 的解与 $\alpha G=0$ 相同，$\bar\lambda,\bar\mu$ 和 $\mu_{\min},\mu_{\max}$ 均不变；所以阈值与 (32.4) 的界不变。若旧解为 $h$，新解可选 $h/u$，原本令 $\min_i(h_i+c)=0$ 的校正现在也缩成 $(h_i+c)/u$。相位相关的击中时间上界因此改变。只由这些等式与界不能推出整个平稳队长分布不变：它们没有确定相位与队长的联合质量，而联合生成元中的相位切换块已经改变。

</div>

## 第三十三章

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

因 $A=-(\lambda+\mu)$，二次式为 $(R-1)(\mu R-\lambda)=0$，根是 $1$ 与 $\rho=\lambda/\mu$。按最小非负解，或按可归一化 $\rho(R)<1$，取后者。边界式自动成为 $-\lambda+\rho\mu=0$，归一化给 $p_0=1-\rho$。于是尾概率是 $\rho^n$，平均队长为 $\rho/(1-\rho)=\lambda/(\mu-\lambda)$。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

块矩阵和两步结果为
$$
A=\begin{pmatrix}-5&1\\1&-7\end{pmatrix},\qquad
R_1=\frac1{34}\begin{pmatrix}7&1\\2&10\end{pmatrix},\qquad
R_2=\frac1{13991}\begin{pmatrix}3366&646\\1360&5066\end{pmatrix}.
$$
确实 $-A-R_1D_\mu=\frac1{34}\begin{pmatrix}149&-38\\-40&198\end{pmatrix}$，行列式分子的值为 $149\cdot198-38\cdot40=27982$。对这块取逆并左乘 $D_\lambda$ 得 $R_2$。第二步的 $(1,1)$ 元比第一个大，因为 $3366\cdot34>7\cdot13991$。第一步在第一次到层 $2$ 时停止；第二步允许先上到 $2$、再回层 $1$ 并积累新的停留。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

$F\mathbf1=\mathbf1$，而 $F=HD_\mu=\mu H$，故 $H\mathbf1=\mathbf1/\mu$。到达率也为常数时，$R\mathbf1=(\lambda/\mu)\mathbf1$，同时最大行和也是 $\lambda/\mu$；本征值下界和范数上界相合，给出谱半径。当有多个相位且环境不可约时，可在同层从一相位走到另一相位并在那里停一段，再发生第一次向下穿越，因此 $H$、$R$ 的非对角条目都严格正，它们并不是对角矩阵。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

把环境链和常速率 $M/M/1$ 队长链用独立时钟构造，它们的联合生成元等于两个边际生成元之和，故独立地取 $\alpha$ 与几何稳态会给出联合稳态；由唯一性，这便是所求 $p_n$。也能直接代入：同相位的向上一层和向下一层的平稳流逐边相消，相位流由 $\alpha G=0$ 平衡。平稳确定时刻的两个坐标独立，不是在说环境不记得它的初相位；例如一场游程第一次跳就向下时，相位没有改变。下一题正给出实际游程中这种记忆未消失的定量例子。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

互换相位不改变游程律，所以 $R$ 与交换坐标的矩阵可交换，具有形式 $\begin{pmatrix}a&b\\b&a\end{pmatrix}$。对对称向量，$a+b=1/2$；对反对称向量，$G$ 的本征值为 $-2$，故 $A=G-3I$ 的本征值为 $-5$。设 $z=a-b$，(33.3) 给 $1-5z+2z^2=0$。谱半径小于 $1$ 排除较大的根，留下 $z=(5-\sqrt{17})/4$。因此 $a=1/4+z/2$、$b=1/4-z/2$。多走 $\ell$ 层时，$R^\ell$ 传递的对称质量按 $(1/2)^\ell$ 缩减，两相位的差额按 $z^\ell$ 缩减；其相对记忆按 $(2z)^\ell$ 衰减，而不是刚上一层就归零。

</div>

## 第三十四章

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

$\mathbb P(R>r)=(a-r)_+/a$ 对 $r\ge0$ 成立，所以 $R$ 在 $[0,a]$ 上均匀，均值为 $a/2$。平稳时点在任何一段确定长度休假内停留的位置是按时间均匀的，而不是总撞见刚启动的那一刻。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

$\nu(s)=\theta/(\theta+s)$、$\mathbb ES=1/\theta$，所以第二因子是 $\theta/(\theta+s)$。额外等待本身仍为速率 $\theta$ 的指数分布，均值是 $1/\theta$；这是指数休假的无记忆性在余寿上的表现。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

$\mathbb ES=1+\int_1^\infty x^{-3/2}\,dx=3$，故周期均值为 $3/(1-\rho)$，有限。但 $\mathbb ES^2=1+\int_1^\infty 2x\,x^{-3/2}\,dx=\infty$，独立余寿的平均也无穷。具体一次等待仍几乎处处有限，这和无穷均值不矛盾。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

$\rho=0.8$，普通平均等待为 $0.4(2^2)/[2(1-0.8)]=4$，额外余寿均值是 $3/2$，故总平均等待 $5.5$。它止于这件工单开始服务，不含自己的工时二；包含自己服务后的平均逗留时间是 $7.5$。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

每周期确含一段休假 $S$，故时间占比 $\mathbb ES/[\mathbb ES/(1-\rho)]=1-\rho$，其余 $\rho$ 是连续处理工作阶段。休假期的正虚拟工作量包含到开工前剩余的休假，所以 $V>0$ 并非服务台正在加工某个工单的判据。

</div>

## 第三十五章

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

$\rho=1/2$，普通平均等待 $W_0$ 的均值为 $0.5$。$a=e^{-1}$，$p=2/(2+2e^{-1})=1/(1+e^{-1})$。余寿均值为一，所以单次规则下总平均等待为 $0.5+1/(1+e^{-1})\approx1.2311$，反复规则下为 $1.5$。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

$a=\theta/(\theta+\lambda)$，$\mathbb ES=1/\theta$，故 $p=\lambda(\theta+\lambda)/[\lambda(\theta+\lambda)+\theta^2]$。$R$ 与 $S$ 同为速率 $\theta$ 的指数，额外等待是概率 $p$ 的指数分量加概率 $1-p$ 的零点，均值为 $p/\theta$。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

普通平均等待趋零，$a\to1$、$p\to0$，单次平均等待也趋零，而反复平均等待趋于 $\mathbb ES^2/(2\mathbb ES)$。若仅放松休假二阶矩条件，仍有 $W_0\to0$ 依概率、$JR\to0$ 依概率（任意正阈值的越界概率至多 $p$），所以单次等待弱趋零，反复等待弱趋于 $R$。无需假设 $\mathbb E R<\infty$；均值结论则不能保留。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

每周期只有休假无到达时才出现真正空等，平均空等占用是 $a/\lambda$。除以平均周期 $(\mathbb ES+a/\lambda)/(1-\rho)$，得 $(1-\rho)(1-p)$。有到达的工单由 PASTA 以同样概率见到零虚拟等待。反复休假没有正长度的空等时间，触零便瞬间重置新休假，因此零点没有稳态质量。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

确定性休假的 $a=e^{-1}$，其额外项非零的概率为 $1/(1+e^{-1})$，平均额外等待为 $1/[2(1+e^{-1})]$。指数休假的 $a=1/2$，非零概率为 $2/3$，平均额外等待也是 $2/3$。因此指数休假使额外项为零的概率更高，却在非零时有更长的平均余寿，使总体额外平均等待反而更大。

</div>

## 第三十六章

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

$\rho=(1/4)\cdot2=1/2$，整批工时 $J$ 是两个独立率一指数时长的和，故 $\mathbb EJ^2=6$。$\mathbb EV=(1/4)\cdot6/[2(1/2)]=3/2$。典型件等概率排第一或第二，批内平均等待 $1/2$，总平均等待二。它不等待的概率为 $(1-\rho)/2=1/4$。批内变换因子是 $(1+\beta(s))/2=(1+1/(1+s))/2$。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

$\Pr(B\ge k+1)=(1-p)^k$，$\mathbb EB=1/p$，因此 $\Pr(K=k)=p(1-p)^k$，$k\ge0$，是从零开始的几何分布。把 $z=\beta(s)$ 代入其生成函数，批内等待变换为 $p/[1-(1-p)\beta(s)]$。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

$\rho=\gamma u$，每批的工作量恰为 $bu$，所以旧工作量均值是 $(\gamma/b)(bu)^2/[2(1-\gamma u)]=\gamma b u^2/[2(1-\gamma u)]$。典型件在 $b$ 个位置中均匀，其批内平均等待是 $u(b-1)/2$。二者相加为所求，它随 $b$ 增长，即使利用率始终相同。固定工作总速率不意味着固定到达时的工作量跳跃。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

因 $\Pr(V>0)=\lambda\mathbb EJ$，旧积压依概率消失。平均旧工作量 $\lambda\mathbb EJ^2/[2(1-\lambda\mathbb EJ)]$ 也趋零。于是典型件的平均等待趋于 $\mathbb ES_1\,\mathbb E[B(B-1)]/(2\mathbb EB)$，零等待概率趋于 $1/\mathbb EB$。若有正概率一批超过一件，则即使工位在多数批到来时是空的，仍有一部分物件要等同批前面的物件。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

$\mathbb EB=2$，典型件属于大小三的批的概率是 $(3/2)/2=3/4$。用尾概率公式得 $\Pr(K=0,1,2)$ 分别为 $1/2,1/4,1/4$，故平均批内等待是 $\mathbb EK=3/4$。先等概率挑批时，大小一的一半批没有等待，大小三时三个位置的前序均值是一；于是批内平均等待是 $1/2$，与典型件的平均并不同。

</div>

## 第三十七章

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

长件先时，两个位置的前缀是零、三，完成时是三、四，分别给平均等待 $3/2$、平均逗留 $7/2$。短件先时，前缀零、一，完成时一、四，平均为 $1/2$ 与 $5/2$。随机排列是二者等权混合，平均分别是一与三。长件从第一位变到第二位，批内等待从零增为一，尽管典型件总体等待下降。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

$\beta(s)=(e^{-s}+e^{-3s})/2$。批内等待是零或 $S$，两种位置等概率，变换 $(1+\beta(s))/2$。批内逗留是 $S$ 或 $2S$，变换 $(\beta(s)+\beta(2s))/2$。错误的乘积是 $(\beta(s)+\beta(s)^2)/2$，漏掉 $(\beta(2s)-\beta(s)^2)/2=\operatorname{Var}(e^{-sS})/2$。若比较全逗留变换，漏项再乘 $V^*(s)$。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

第一小的时长 $\Delta_1$ 服从率 $3\mu$ 的指数；给定哪一项首先达到最小时刻及该时刻的值，无记忆性使另外两项的超额长度仍是独立率 $\mu$ 指数，所以第二、第一小之差 $\Delta_2$ 服从率 $2\mu$ 的指数，且独立于 $\Delta_1$。三个位置的批内等待是 $0,\Delta_1,2\Delta_1+\Delta_2$。变换为 $\{1+3\mu/(3\mu+s)+[3\mu/(3\mu+2s)] [2\mu/(2\mu+s)]\}/3$，平均等待为 $1/(2\mu)$。随机排序的平均先序数是一，故平均等待是 $1/\mu$。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

两个时长只有在取值不同才有绝对差二，而这发生的概率是 $1/2$，故 $\mathbb E|S_1-S_2|=1$。三对各贡献一半的均值改善，分摊到三件即 $1/2$。也可直接算：随机顺序的先序数均值一，即等待均值二；短工时顺序的每对贡献较短工时，其期望为 $1\cdot(3/4)+3\cdot(1/4)=3/2$，批内平均等待也为 $3/2$，相差 $1/2$。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

所有时长严格为正时，旧积压必须为零，且只有典型件所在的位置是第一位，才能不等。这个位置在典型件抽法下的概率为 $1/\mathbb EB$，与旧积压独立，因此零等待质量与次序无关。若两件时长是零与一，在旧积压为零时，先做零工时件会使两件都能在到达时开始；先做一工时件只使第一件立即开始。旧工作量在相同输入下不变，零等待概率却从 $(1-\rho)/2$ 变成 $1-\rho$。

</div>


## 第三十八章

[返回本章](38_shortest_of_sampled_queues_fluid_limit.md)

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

**解 38.1。** 由尾平方作相邻差，概率依序为 $1-.7^2=.51$、$.7^2-.3^2=.40$、$.3^2-.1^2=.08$ 和 $.1^2=.01$，和为一。$U_1^N$ 的漂移为 $.8(.51)-(.7-.3)=.008$；$U_2^N$ 的漂移为 $.8(.40)-(.3-.1)=.12$。虽然忙台比例短时间近乎不变，长度达到二的比例正在明显增加，两件事可以同时成立。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

**解 38.2。** 全空时 $F_1=\lambda$，故 $u_1(t)=\lambda t+o(t)$。由于 $0\le u_3\le u_2$，第二层有 $u_2'\le\lambda u_1^d$，积分先给 $u_2=O(t^{d+1})$。同时
$$
u_2'=\lambda u_1^d-\lambda u_2^d-u_2+u_3
=\lambda^{d+1}t^d+o(t^d),
$$
因为后三项绝对值不超过 $(\lambda+2)u_2=O(t^{d+1})$。从零积分得到所求系数。这个推导保留了注意到的尺度差：第二层由多次同时发现非空台才开始累积。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

**解 38.3。** 初始误差为零，定理 38.2 给最大误差至多 $e^{LT}\sup_{t\le T}\|M^N(t)\|_\infty$，$L=2\lambda d+2$。用式 (38.5) 与 Markov 不等式，所求事件概率至多
$$
\min\{1,4(\lambda+1)T e^{2LT}/(N\varepsilon^2)\}.
$$
指数系数在 $T$ 大时可能压过 $N$，所以这个证明控制固定时间窗的流体极限，不能据此把时间无穷和台数无穷调序。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

**解 38.4。** 尾比例为 $u_k$，符合条件的台数 $m=Nu_k$ 是整数；无放回概率为 $(m)_d/(N)_d$，若 $m<d$ 则为零。可先生成有放回的 $d$ 个索引；若无重复，直接接受它作为无放回样本，否则重抽一个独立均匀无放回序列。无重复时的有放回索引条件于无重复正有无放回分布，因此此耦合具有正确边缘。它们的任意事件概率差不超过碰撞概率 $\binom d2/N$。对相邻两层的概率差，保守地加两次，漂移误差至多 $2\lambda\binom d2/N$；固定 $d$ 时趋零，服务项不变。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

**解 38.5。** 每次到达令 $\bar Q_N$ 加 $1/N$，达到率 $N\lambda$；完成令它减 $1/N$，合强度为忙台数 $NU_1^N$。有限时间全部事件数由有限均值的 Poisson 时钟控制，故补偿鞅可取期望。于是
$$
\mathbb E\bar Q_N(t)-\mathbb E\bar Q_N(0)=\int_0^t(\lambda-\mathbb E U_1^N(s))\,ds.
$$
又有 $\bar Q_N=\sum_k U_k^N$，每台排 $q$ 项恰贡献 $q$ 个尾指示。式 (38.6) 是流体方程里的同一质量结构；仅由固定层的弱收敛不能反推总质量自动收敛，还需尾部一致可积一类控制。

</div>

## 第三十九章

[返回本章](39_shortest_of_choices_stationary_double_exponential_tail.md)

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

**解 39.1。** $d=2$ 时四层分别为 $(3/4)^1,(3/4)^3,(3/4)^7,(3/4)^{15}$，约为 $.7500,.4219,.1335,.0134$。按式 (38.1) 和平稳极限，选中队长至少为二的概率趋于 $(u_2^*)^2=(3/4)^6$。这里 Poisson 到达见到的前一刻状态有平稳分布，或直接用平稳率 $N\lambda\,\mathbb E[(U_2^N)^2]$ 除以 $N\lambda$。$d=1$ 时相应概率只为 $u_2^*=(3/4)^2$。两种模型忙台比例相同，但敏感层的所见概率很不一样。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

**解 39.2。** 引理 39.2 保证 $\bar Q_N$ 有有限期望，且平稳下各时刻的期望相等。上一章任务数账给任意 $t>0$ 有 $0=t(\lambda-\mathbb EU_1^N)$，故等式成立。平稳逐层方程用的是 $(U_k^N)^d$ 的期望，不是 $\mathbb E U_k^N$ 的 $d$ 次幂。精确望远镜化可得 $\mathbb EU_{k+1}^N=\lambda\mathbb E[(U_k^N)^d]$；至于能否把右边换成均值的幂，要用占用量集中而不是平稳性本身。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

**解 39.3。** 右移三层，超解前五层为 $1,1,1,3/4,(3/4)^3$。第三层上升项 $\lambda(1^2-1^2)=0$，下降项为 $1-3/4$，故漂移 $-1/4$；其他层由前几层取满以及平衡递推给零。初始尾逐层不超过超解，故任意时刻 $u_5(t)\le(3/4)^3=27/64$。此界虽然高于最终平衡的第五层，但精确体现了一个随时间不变的可和右尾控制。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

**解 39.4。** 取 $c=3(1-\lambda)/2$，由 $Aq\le c q^2+A^2/(4c)$，$A=3(1+\lambda)$，可取 $C'_\lambda=\lambda+A^2/(4c)$，于是 $C_\lambda=C'_\lambda/c$。根据定理 39.3 证明中的尾账，$\mathbb E_{\pi_N}\sum_{k>K}U_k^N\le C_\lambda/K$。用 Markov 不等式，概率至多 $\min(1,C_\lambda/(K\varepsilon))$，对所有 $N$ 同时成立。该粗界不是双指数的近似，但足以把有限截层的收敛提升为总尾质量的收敛。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

**解 39.5。** 全部 $d$ 次都抽中 $i$ 的标记概率为 $N^{-d}$，所以对应到达经过独立 Poisson 稀释后的速率为 $\alpha=\lambda N^{1-d}\in(0,1)$。另构造一台只接这个流的辅助队列，初值取零，并和第 $i$ 台共享同一个完成时钟，以便逐路径比较。原台还接其他到达，且一次完成把正队长减一、不会颠倒大小，因此逐路径原台队长不小于这个辅助队长。将原系统置于平稳并让时间增加，辅助的单台 $M/M/1$ 收敛到尾为 $\alpha^k$ 的几何分布，从而得下界。固定 $N$ 时这是随 $k$ 单指数的正下界，不能被一条对任意深尾都双指数下降的上界所覆盖；大系统平衡公式先让 $N$ 对固定 $k$ 增长，顺序不同。

</div>


## 第四十章

[返回本章](40_finite_buffer_eigenvalues_and_relaxation.md)

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

设满队概率为 $u(t)$。由前向方程，$u'=\lambda(1-u)-\mu u$，$u(0)=0$，故
$$
 u(t)=\frac{\lambda}{\lambda+\mu}(1-e^{-(\lambda+\mu)t}).
$$
两态总变差只是满队概率与平稳满队概率的差之绝对值，等于 $\lambda e^{-(\lambda+\mu)t}/(\lambda+\mu)$。定理 40.2 在 $m=2$ 时唯一非零衰减率为 $\lambda+\mu-2\sqrt{\lambda\mu}\cos(\pi/2)=\lambda+\mu$，正和方程一致。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

$\pi=(1,2,4)/7$，$\gamma_1=3-\sqrt2,\ \gamma_2=3+\sqrt2$。两条单位边模态在第零条边上的平方都为 $1/2$，人数模态在状态零的值为 $\sqrt\lambda\,u_j(0)/\sqrt{\gamma_j}$，故 $v_j(0)^2=1/\gamma_j$。于是
$$
 P_t(0,0)=\frac17+\frac{e^{-(3-\sqrt2)t}}{3-\sqrt2}
                   +\frac{e^{-(3+\sqrt2)t}}{3+\sqrt2}.
$$
因 $\gamma_1+\gamma_2=6$、$\gamma_1\gamma_2=7$，两系数和为 $6/7$，故 $t=0$ 得一；长时两项均消失只余 $1/7$。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

设 $i=(m-1)/2$，则 $(i+1/2)\theta_j=j\pi/2$。第一模态和所有奇数模态在 $i$ 上为零，第二模态值为 $-\sqrt2$（$m\ge3$ 时它存在）。式（40.3）的等式给 $\chi^2(P_t(i,\cdot),\pi)=2 e^{-2\gamma_2t}+o(e^{-2\gamma_2t})$。这是 $\chi^2$ 值本身不是其平方根；衰减指数中因此有第二模态率的两倍。若只有一个非零偶数模态，首项已经是整个式子。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

令 $A=\{i:i\ge K/2\}$。从空出发，进入 $A$ 至少要累积 $K/2$ 次尝试到达；删除服务和阻塞只会增加最终人数。时刻 $t_K$ 的尝试数均值、方差都是 $K/4$，故 $P_{t_K}(0,A)\le4/K$ 由 Chebyshev 得到。另一方面 $\rho>1$，$\pi(A^c)\le (K+1)\rho^{-K/2}$，因为分母至少含 $\rho^K$，而 $A^c$ 里的所有幂不超过 $\rho^{K/2}$。所以 $\pi(A)\to1$，由一个集合的质量差即得总变差趋一。这没有违背谱隙：固定 $\rho>1$ 时空队平稳概率指数小，式（40.3）的起始常数也随容量指数增大，不能只看固定的指数率。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

最坏起点下（40.4）为 $\frac12 e^{-\gamma_1t}$，故混合至少需 $\log2/\gamma_1$；由 $\sin x\le x$，下界至少为 $m^2\log2/(a\pi^2)$。上界取 $c=1/2$，在 $t=m^2/(2a)$ 时，式（40.5）后的总变差界不超过 $\frac12(2/(e^4-1))^{1/2}<1/4$，用的是 $j^2\ge j$ 的几何和。于是
$$
 \frac{\log2}{\pi^2}\frac{m^2}{a}\le t_{\rm mix}\le\frac12\frac{m^2}{a}.
$$
这里的两个常数不是最优的，但对所有容量统一，不会多出 $\log m$。

</div>

## 第四十一章

[返回本章](41_near_critical_finite_buffer_reflected_heat_kernel.md)

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

把 $x=1/2$ 代入例题 41.3，$\cos(j\pi/2)$ 对所有奇数为零，首先有 $j=2$ 的系数 $-1$。因此当 $s\to\infty$，
$$
 q_s(1/2,y)=1-2 e^{-4\pi^2s}\cos(2\pi y)+O(e^{-16\pi^2s})
$$
对所有 $y\in[0,1]$ 一致。余项从 $j=4$ 起，用 $|\cos|\le1$ 和指数尾和即可证明。衰减不是最坏起点的 $e^{-\pi^2s}$，因为中点使第一个模态恰好消失。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

当 $\beta\ne0$ 时，$p(0)=\beta/(e^\beta-1)$，$p(1)=\beta e^\beta/(e^\beta-1)$，两者在正负 $\beta$ 下都为正，差为 $\beta$。由流量平衡得到 $\lambda_m/\mu-1=(\lambda_m/\mu)B_m-I_m$。两边乘 $m$ 后，左边 $m(e^{\beta/m}-1)\to\beta$，右边由（41.8）的两个分别收敛量给 $p(1)-p(0)$。左边只用到有限队的到离守恒，提供独立的差值核对。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

写 $c=j\pi$，暂略去 $f_j$ 的常系数。$f_j=c\cos(cx)+b\sin(cx)$、$f'_j=-c^2\sin(cx)+bc\cos(cx)$，所以 $f'_j-bf_j=-(c^2+b^2)\sin(cx)$，在零、一同时为零。因 $h_j$ 是常数乘 $e^{-bx}f_j$，其导数端点也为零。再以 $\beta=2b$ 算 $\mathcal L(e^{-bx}f_j)=e^{-bx}(f''_j-b^2 f_j)=-a_j e^{-bx}f_j$。$f_j$ 本身一般满足 Robin 边界 $f'_j=b f_j$ 而不是零导数，缺少平稳权重的变换会换错算子。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

对任意格点 $y=x_k,z=x_\ell$，两时刻联合质量为 $P^{(m)}_{t_m(s_1)}(i_m,k) P^{(m)}_{t_m(s_2-s_1)}(k,\ell)$。把每项乘 $m$ 再用（41.4），得到在所有格点上两项乘积一致趋向 $q_{s_1}(x,y)q_{s_2-s_1}(y,z)$。用二维 Riemann 和对连续测试函数积分即得联合极限密度。两时刻甚至所有有限维分布都不能代替路径紧性；原过程还是跳路径，若想证明极限连续，还要控制小时间内的振幅或在适当路径空间处理插值。热核一致极限只覆盖时间离零固定正距离的情形。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

写 $b_m=(m/2)\log(\lambda_m/\mu)$。由初等对数展开，$b_m\to\beta/2=b$，且序列有界。在（41.5）和（41.6）置 $\delta_m=e^{b_m/m}$，仍有 $\delta_m\to1$、$m(\delta_m-1)\to b$，且所有大 $m$ 的 $\delta_m$ 有统一正下界。故逐模态极限、高频控制与指数尾和完全保留；平稳几何权的高度则变成与 $e^{2b_m x_i}$ 成比例的 Riemann 和，仍一致趋向 $p(x_i)$。因此核和两端高度都收敛到同一物件。两模型的有限谱率与阻塞概率可不同，论证只说明这种差异在所选尺度上消失。

</div>


## 第四十二章

[返回本章](42_queue_occupation_poisson_equation_and_exact_variance.md)

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

$\pi_0=\mu/(\lambda+\mu)$、$\pi_1=\lambda/(\lambda+\mu)$，边的 $c_0=\lambda\mu/(\lambda+\mu)$。满员中心读数在零状态为 $-\pi_1$，故 $F_0=-\pi_0\pi_1$。由（42.3）得 $2(\pi_0\pi_1)^2/c_0=2\lambda\mu/(\lambda+\mu)^3$。也可用两状态链只有一条中心方向，故满员中心读数的协方差是 $\pi_0\pi_1e^{-(\lambda+\mu)t}$；两倍时间积分给同一答案。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

取 $N=K+1$。从 $F_i=-(i+1)/N^2$、$c_i=\mu/N$ 得 $h(i+1)-h(i)=(i+1)/(\mu N)$，累加得到 $h(i)=i(i+1)/(2\mu N)$。所以 $h(K)=(N-1)/(2\mu)$，而 $\sum_{i=0}^{N-1}h(i)=(N^2-1)/(6\mu)$。直接计算，两倍内积 $2h(K)/N-2\sum_i h(i)/N^2$ 等于 $(N-1)(2N-1)/(3\mu N^2)$，正好和例题一致。把 $h$ 整体加常数也不会改变这项，因为 $f$ 已中心化。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

以 $\pi_i=1/N$ 累加 $g_i=i-(N-1)/2$，得到 $F_i=(i+1)(i+1-N)/(2N)$。将公式改写成 $(2\mu N)^{-1}[N^2\sum j^2-2N\sum j^3+\sum j^4]$，三个和均从 $1$ 到 $N-1$。代入 $N(N-1)(2N-1)/6$、$N^2(N-1)^2/4$ 和 $(N-1)N(2N-1)(3N^2-3N-1)/30$，得 $(N^4-1)/(60\mu)$。若观察的是 $i/N$，相当于 $g/N$，故方差再除以 $N^2$，其领头项为 $N^2/(60\mu)$。人数比例虽始终在单位区间，时间上的惯性仍随容量平方增长。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

写 $P_i=\sum_{j=0}^i\pi_j$。对每条边 $i<K$，空队前缀为 $\pi_0(1-P_i)$，满队前缀为 $-\pi_K P_i$。不可约、容量至少一时 $P_i\in(0,1)$，所以每一项 $2F_i(f)F_i(g)/c_i$ 都严格负，长期协方差因此严格负。只加两份边际方差会漏掉两个交叉项，对两者之和高估长期方差，对两者之差则低估。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

$C_f(t)=\|f\|_\pi^2 e^{-\gamma t}$。积分并化简，
$$
 T\operatorname{Var}(A_T(f)/T)
  =2\|f\|_\pi^2
   \left[\frac1\gamma-\frac{1-e^{-\gamma T}}{T\gamma^2}\right].
$$
长期极限为 $2\|f\|_\pi^2/\gamma$；有限记录比它少 $2\|f\|_\pi^2(1-e^{-\gamma T})/(T\gamma^2)$。若最慢衰减率很小，记录时间只有其倒数的量级就不能把这个差立刻忽略。

</div>

## 第四十三章

[返回本章](43_diffusive_occupation_variance_and_boundary_regulators.md)

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

无漂移时 $p=1$，$P(x)=x$，两个前缀为 $1-x$ 和 $-x$。两份自方差分别是 $2\int_0^1(1-x)^2dx=2/3$ 和 $2\int_0^1x^2dx=2/3$，互协方差 $-2\int_0^1x(1-x)dx=-1/3$。合成和时用两份自方差加两倍协方差，得到 $2/3$；合成差时减两倍协方差，得到 $2$。这也与前缀和 $1-2x$、前缀差 $1$ 的直接积分相同。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

普通比例的平稳平均是 $1/2$，前缀为 $F(x)=-x(1-x)/2$。因此自方差 $2\int_0^1F^2=\tfrac12\int_0^1x^2(1-x)^2dx=1/60$。它和左推力的协方差为 $2\int_0^1F(1-x)dx=-\int_0^1x(1-x)^2dx=-1/12$；与右推力的协方差是 $2\int_0^1F(-x)dx=\int_0^1x^2(1-x)dx=1/12$。一负一正的符号来自同一份前缀积分，三个读数不能分别当成独立平均量。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

差的前缀为 $p(0)(1-P(x))+p(1)P(x)$。因 $p(1)-p(0)=\beta$ 且 $p(x)-p(0)=\beta P(x)$，它恰等于 $p(x)$，故自方差 $2\int_0^1p=2$。另一方面，中心推力差由反射方程写成
$$
 K^0_T-K^1_T-[p(0)-p(1)]T=X_T-X_0-\sqrt2W_T .
$$
有界的状态差不贡献长期方差，且与 $W_T$ 的协方差除以 $T$ 趋零。因此只剩 $2\operatorname{Var}(W_T)/T=2$。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

左、右前缀在内点分别是正的 $p(0)[1-P(x)]$ 与负的 $-p(1)P(x)$。因此互协方差为
$$
 -2p(0)p(1)\int_0^1\frac{P(x)[1-P(x)]}{p(x)}\,dx<0 .
$$
$p$ 在整个区间严格正，内点有 $0<P(x)<1$，所以积分是严格正的，前面的负号不能被漂移翻转。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

若把扩散时钟记作 $s=\mu t/m^2$，在同样读数尺度下，高速走过更长的物理时间使物理长期方差等于扩散时钟长期方差的 $m^2/\mu$ 倍。普通比例不另缩放，因此物理长期方差为 $m^2/(60\mu)\,[1+o(1)]$。满队指示在定理里先乘了 $m$，恢复原读数还需除以 $m^2$，故物理长期方差趋于 $2/(3\mu)$。这与第四十二章用逐边和直接算出的等速有限队列极限一致；比较的仍是占用时间，不是拒绝顾客的计数。

</div>


## 第四十四章

<div data-mb-solution="ch44-ex01-answer" data-mb-for="ch44-ex01">

因为服务时间恒为二，时刻 $t$ 的活跃任务来自 $[\max(0,t-2),t]$ 的到达（端点不影响强度），所以 $m(t)=3\min(t,2)$。三个时刻的均值依次为三、六、六。$t=1,u=3$ 之间没有正长度的共同到达区间，因为早在一之前到达的任务到三时已结束，故 $b(1,3)=0$，占用协方差为零。

</div>

<div data-mb-solution="ch44-ex02-answer" data-mb-for="ch44-ex02">

将强度和服务尾函数代入（44.1），得到
$$
 m(t)=4\int_0^t e^{-s}e^{-2(t-s)}\,ds
 =4e^{-2t}(e^t-1)=4(e^{-t}-e^{-2t}).
$$
它从零增长，在 $t=\log2$ 附近达到最大值，然后因输入指数减弱而下降。与 $4e^{-t}/2$ 不同，不能直接把时变强度乘平均服务时长。

</div>

<div data-mb-solution="ch44-ex03-answer" data-mb-for="ch44-ex03">

指数服务给共同占用均值 $b(1,2)=m(1)e^{-2}=4(e^{-3}-e^{-4})$。因此依（44.3），条件 $N(2)$ 等于两个独立计数之和：
$$
 \operatorname{Bin}(5,e^{-2})+
 \operatorname{Pois}(m(2)-b(1,2))
 =\operatorname{Bin}(5,e^{-2})+\operatorname{Pois}(4(e^{-2}-e^{-3})).
$$
前一项代表旧任务在两之间仍未完成，后一项代表之后到达且此刻仍占用的任务。

</div>

<div data-mb-solution="ch44-ex04-answer" data-mb-for="ch44-ex04">

离开窗口 $[3,5]$ 的客户恰是从 $[1,3]$ 到达的客户。与输入窗口 $[0,3]$ 的交集长度为二，故由（44.5）协方差为 $3\cdot2=6$。两个计数边缘都是 Poisson，但共享了同一批任务，不相互独立。

</div>

<div data-mb-solution="ch44-ex05-answer" data-mb-for="ch44-ex05">

由（44.6），平均值为 $6/2=3$，振幅为 $6(1/2)/\sqrt{2^2+2^2}=3/(2\sqrt2)$，相位滞后为 $\arctan(1)=\pi/4$。相对于平均值的振幅为 $1/(2\sqrt2)$，因此均值曲线是 $3+[3/(2\sqrt2)]\cos(2t-\pi/4)$。在时间单位上，$\pi/4$ 的相位滞后对应 $\pi/8$ 的高峰延时。

</div>

## 第四十五章

<div data-mb-solution="ch45-ex01-answer" data-mb-for="ch45-ex01">

给定 $L$ 后，平稳占用参数 $M=L/2$，所以 $\mathbb EN=\mathbb EM=3/2$。又 $\operatorname{Var}M=2/4=1/2$，由（45.1）得 $\operatorname{Var}N=3/2+1/2=2$。平均值相同的普通 Poisson 占用方差只有 $3/2$，额外的 $1/2$ 来自随机的长期强度。

</div>

<div data-mb-solution="ch45-ex02-answer" data-mb-for="ch45-ex02">

$\pi_1=1/4,\pi_0=3/4,\gamma=4,\Delta=4$。于是 $\overline\lambda=2+4(1/4)=3$，$v_\Lambda=16(1/4)(3/4)=3$。由（45.3），$\mathbb EM=3/2$、$\operatorname{Var}M=3/[2(2+4)]=1/4$，故占用方差为 $3/2+1/4=7/4$。

</div>

<div data-mb-solution="ch45-ex03-answer" data-mb-for="ch45-ex03">

$H\sim\operatorname{Beta}(1/2,3/2)$，由（45.6）得到均值 $m_1=(1/2)/2=1/4$，二阶矩 $m_2=m_1(1/2+1)/(2+1)=1/8$，故方差为 $1/8-1/16=1/16$。这里 $M=(2+4H)/2=1+2H$，所以 $\operatorname{Var}M=4(1/16)=1/4$，与上一题一致。

</div>

<div data-mb-solution="ch45-ex04-answer" data-mb-for="ch45-ex04">

$M=cH$，Poisson 条件下降阶乘矩分别为 $M,M^2$。取期望及用（45.6），得
$$
 \mathbb EN=c\frac a{a+b},\qquad
 \mathbb E[N(N-1)]=c^2\frac{a(a+\beta)}{(a+b)(a+b+\beta)}.
$$
后一项比第一项的平方多出 $c^2\operatorname{Var}H$；因 $a,b,\beta$ 严格正且 $c>0$，这个差严格正，而普通 Poisson 变量的二阶下降阶乘矩恒等于均值的平方。

</div>

<div data-mb-solution="ch45-ex05-answer" data-mb-for="ch45-ex05">

慢环境令 $a+b=c\downarrow0$、平稳比例保持不变，由（45.3）与（45.1）得到占用方差极限
$$
 \overline\lambda/\beta+v_\Lambda/\beta^2.
$$
快环境令 $c\to\infty$ 时，附加项 $v_\Lambda/[\beta(\beta+c)]$ 趋零，极限只有 $\overline\lambda/\beta$。在两个强度不同且平稳比例均严格正时 $v_\Lambda>0$，故慢环境的方差严格更大；若强度恒定则两者相同。

</div>


## 第四十六章

<div data-mb-solution="ch46-ex01-answer" data-mb-for="ch46-ex01">

可行状态为 $(0,0),(1,0),(2,0),(0,1)$，乘积权重依次 $1,1,1/2,2$，故 $Z=9/2$。第一类可接受状态为 $(0,0),(1,0)$，接受率 $2/(9/2)=4/9$，阻塞率 $5/9$。第二类只有零状态可接受，接受率 $2/9$，阻塞率 $7/9$。两类由不同需求竞争同一容量。

</div>

<div data-mb-solution="ch46-ex02-answer" data-mb-for="ch46-ex02">

$Z=(1+1)^2+1=5$。$q_1=q_2=2/5$、$q_3=1/5$。由 $\mathbb En_j=\rho_jq_j$，平均人数分别为 $2/5,2/5,1/5$。第一资源占用 $n_1+n_3$、第二资源占用 $n_2+n_3$，所以两者期望各为 $3/5$。

</div>

<div data-mb-solution="ch46-ex03-answer" data-mb-for="ch46-ex03">

若某资源 $a_{\ell j}>C_\ell$，那么只要 $n_j\ge1$，第 $\ell$ 项资源需求至少 $a_{\ell j}$，不满足可行条件。故每个可行状态都满足 $n_j=0$，第 $j$ 类的任何到达均不能接纳，阻塞概率一。所有可行状态权重中 $\rho_j^{n_j}/n_j!=1$，$Z(C)$ 不依赖 $\rho_j$，因此 $\partial\log Z/\partial\theta_j=0$，亦与平均占用为零一致。

</div>

<div data-mb-solution="ch46-ex04-answer" data-mb-for="ch46-ex04">

对函数 $f(n)=n_j$，链的生成元给
$$
 (\mathcal L f)(n)=\lambda_j I_j(n)-\mu_j n_j .
$$
平稳下有 $\mathbb E_\pi \mathcal L f=0$（有限状态交换求和或由平稳期望对时间的导数给出），所以 $\lambda_j\mathbb E I_j=\mu_j\mathbb En_j$。由 Poisson 到达观察 $\mathbb E I_j=q_j$，除以 $\mu_j$ 即 $\mathbb En_j=\rho_jq_j$。这一流量守恒证明不需要重新计算配分函数和。

</div>

<div data-mb-solution="ch46-ex05-answer" data-mb-for="ch46-ex05">

三类负载一时五个可行状态权重均一；第一、二类同时在服仅有状态 $(1,1,0)$，所以 $\mathbb En_1n_2=1/5$，$\mathbb En_1=\mathbb En_2=2/5$，协方差 $1/5-4/25=1/25$。对 $Z=(1+\rho_1)(1+\rho_2)+\rho_3$，在此点 $\partial_{\theta_1}Z=\partial_{\theta_2}Z=2$，混合二阶导数为 $\rho_1\rho_2=1$，故 $\partial_{\theta_1}\partial_{\theta_2}\log Z=1/5-2\cdot2/25=1/25$，吻合（46.3）。

</div>

## 第四十七章

<div data-mb-solution="ch47-ex01-answer" data-mb-for="ch47-ex01">

递推给 $g(0)=1$、$g(1)=2$。$2g(2)=2g(1)+2g(0)=6$，所以 $g(2)=3$；$3g(3)=2g(2)+2g(1)=10$，所以 $g(3)=10/3$。总和 $Z(3)=1+2+3+10/3=28/3$。第一类阻塞只占最后一格，$B_1=(10/3)/(28/3)=5/14$；第二类占边界两格，$B_2=(3+10/3)/(28/3)=19/28$。

</div>

<div data-mb-solution="ch47-ex02-answer" data-mb-for="ch47-ex02">

若 $b_j=1$，递推化为 $u g(u)=(\sum_j\rho_j)g(u-1)$，从 $g(0)=1$ 得 $g(u)=\rho^u/u!$，其中 $\rho=\sum_j\rho_j$。每类阻塞都恰在总占用为 $C$ 时发生，所以 $B_j=(\rho^C/C!)/\sum_{u=0}^C\rho^u/u!$，正是单位需求的 Erlang 损失概率。

</div>

<div data-mb-solution="ch47-ex03-answer" data-mb-for="ch47-ex03">

$m=2+4(1/2)=4$，$v=2^2+4^2(1/2)=12$。需求最大公因数为二，改每两个旧单位作为一个新单位得到需求 $1,2$、$m'=2,v'=3,\beta'=\beta/2$。新容量是旧容量的除二下取整，仍给相同可行状态和阻塞事件。因为 $b'_j/\sqrt{v'}=b_j/\sqrt v$ 且 $\beta'/\sqrt{v'}=\beta/\sqrt v$，新网络的（47.5）正等于原单位公式，不会多出一个格点因子。

</div>

<div data-mb-solution="ch47-ex04-answer" data-mb-for="ch47-ex04">

此处 $v=5,\beta=\sqrt5$，所以 $\beta/\sqrt v=1$。两个 $\sqrt h B_j$ 的极限依次为 $\varphi(1)/[\sqrt5\,\Phi(1)]$、$2\varphi(1)/[\sqrt5\,\Phi(1)]$。相对 $\beta=0$ 的共同变化因子为 $(\varphi(1)/\Phi(1))/(\varphi(0)/\Phi(0))=e^{-1/2}/[2\Phi(1)]<1$，表示增加容量备用有效降低首阶阻塞率。

</div>

<div data-mb-solution="ch47-ex05-answer" data-mb-for="ch47-ex05">

记实际占用 $U_h$，由（47.3）它服从 $L_h\mid L_h\le C_h$。对任意 $x<\beta$，充分大 $h$ 时 $(U_h-hm)/\sqrt h\le x$ 的条件分子对应 $L_h\le hm+x\sqrt h$，中心极限定理给极限 $\Phi(x/\sqrt v)/\Phi(\beta/\sqrt v)$；若 $x>\beta$，极限为一。$x=\beta$ 处也连续，故得到截断正态弱极限。它只约束固定宽度的缩放区间概率；（47.3）的阻塞带在缩放后宽度为 $b_j/\sqrt h$ 趋零，且还要乘 $\sqrt h$ 提取首阶概率。弱收敛不保证这类缩小窗口的速率，需要引理 47.4 的局部概率极限。

</div>


## 第四十八章

<div data-mb-solution="ch48-ex01-answer" data-mb-for="ch48-ex01">

由（48.1），第一步工作量为 $(0+3-2)^+=1$，第二步为 $(1+1-2)^+=0$，第三步为 $(0+4-2)^+=2$。所以三步之后依次是 $1,0,2$。第二步到达时队列原有工作与新服务恰好在下一次到达前完成。

</div>

<div data-mb-solution="ch48-ex02-answer" data-mb-for="ch48-ex02">

$\bar q=(1/4+3/4)/2=1/2$，且 $\operatorname{Var}(q)=(1/4)^2=1/16$，由（48.3）它就是两个阈值指示变量的协方差。最大时间的尾概率是

$$
 1-\tfrac12[(3/4)^2+(1/4)^2]=1-5/16=11/16 .
$$

两个指示变量虽然条件独立，但边缘上一起超时的概率受到共同历史影响。

</div>

<div data-mb-solution="ch48-ex03-answer" data-mb-for="ch48-ex03">

由（48.4），真实尾概率为 $1-\tfrac12[(3/4)^3+(1/4)^3]=1-7/32=25/32$。如果三条支路各自独立且具有同边缘尾概率 $1/2$，尾概率为 $1-(1/2)^3=7/8=28/32$。可见独立近似较大，差为 $3/32$。

</div>

<div data-mb-solution="ch48-ex04-answer" data-mb-for="ch48-ex04">

对两条支路，共同历史下的真实尾概率 $\mathbb E[2q-q^2]=2\bar q-\mathbb E q^2$。独立同边缘近似为 $2\bar q-\bar q^2$。后者减去前者得 $\mathbb E q^2-\bar q^2=\operatorname{Var}(q)$，恰为非负差额；条件尾概率不随历史变化时差为零。

</div>

<div data-mb-solution="ch48-ex05-answer" data-mb-for="ch48-ex05">

到达间隔确定意味着（48.2）中的过去间隔向量全为常数。每个 $W_j$ 只依赖各自独立的服务序列，再加入独立的新服务时间 $B_{0,j}$ 后，整个支路完成时间仍相互独立。于是给定共同历史的 $q_t$ 就是确定的边缘尾概率 $\bar q_t$，由（48.4）真实尾为 $1-(1-\bar q_t)^d$，正好达到（48.5）的右侧上界。

</div>

## 第四十九章

<div data-mb-solution="ch49-ex01-answer" data-mb-for="ch49-ex01">

（49.1）给 $\psi_1(\theta)=-\theta-\log(1-\theta/2)$，调整指数方程为 $-\log(1-\theta/2)=\theta$。在 $\theta=1$ 处 $\psi_1(1)=-1+\log2<0$，而 $\theta\uparrow2$ 时趋正无穷。由命题 49.1 唯一正根存在且严格位于一与二之间。

</div>

<div data-mb-solution="ch49-ex02-answer" data-mb-for="ch49-ex02">

倾斜服务密度为 $\mu e^{-\theta_c c}e^{-(\mu-\theta_c)b}$（$b\ge0$）。正根满足 $e^{-\theta_c c}=1-\theta_c/\mu$，故此密度恰为 $(\mu-\theta_c)e^{-(\mu-\theta_c)b}$，即速率 $\mu-\theta_c$ 的指数律。增量均值 $1/(\mu-\theta_c)-c=\psi_c'(\theta_c)>0$；严格正性来自严格凸的 $\psi_c$ 在正根处已经越过其唯一最低点。

</div>

<div data-mb-solution="ch49-ex03-answer" data-mb-for="ch49-ex03">

每连续两个间隔的和为四，所以任意前 $m$ 项间隔和与 $2m$ 的差为零或正负一（取决于起始相位），绝对值不超过一。因此对所有 $m\ge0$，$(2-\varepsilon)m-1\le \sum A_{-i}\le(2+\varepsilon)m+1$，满足所述夹逼。只要取 $0<\varepsilon<1$ 就可使用定理 49.3 证明中的固定间隔比较；令 $\varepsilon\downarrow0$，条件指数是 $-\log(1-\theta)=2\theta$ 的唯一正根。

</div>

<div data-mb-solution="ch49-ex04-answer" data-mb-for="ch49-ex04">

给定历史后独立，故对 $x\ge0$，$\mathbb P(W^{(d)}\le x)=(1-e^{-2x})^d$；对 $x<0$ 为零。代入 $x=(\log d+y)/2$（固定 $y$，充分大 $d$ 时非负），得到 $(1-e^{-y}/d)^d\to\exp(-e^{-y})$，即 Gumbel 分布函数。这里条件尾部恰是完整指数形式，因而可推出比分布尾指数本身更强的中心化极限。

</div>

<div data-mb-solution="ch49-ex05-answer" data-mb-for="ch49-ex05">

两系统单支路的 M/M/1 边缘尾指数均为 $\mu-\lambda=2$。共享到达平均间隔 $a=1$，固定间隔函数 $\psi_1(\theta)=-\theta-\log(1-\theta/3)$，在 $\theta=2$ 时等于 $-2+\log3<0$。由唯一正根性质，它的 $\theta_a$ 必严格大于二，且小于三。因此共享到达最大工作量的对数尺度 $1/\theta_a<1/2$，独立到达模型则为 $1/2$。

</div>


## 第五十章

<div data-mb-solution="ch50-ex01-answer" data-mb-for="ch50-ex01">

由推论 50.5，平均队长 $\mathbb EN=\lambda\mathbb ET=2\cdot3=6$，方差 $2\cdot3+2^2\cdot4=22$。同时 $\mathbb ET^2=\operatorname{Var}(T)+(\mathbb ET)^2=4+9=13$，故二阶阶乘矩 $\mathbb E[N(N-1)]=2^2\cdot13=52$。核对 $\operatorname{Var}(N)=52+6-6^2=22$。

</div>

<div data-mb-solution="ch50-ex02-answer" data-mb-for="ch50-ex02">

逗留时间变换为 $\widetilde T(s)=3/(3+s)$。由（50.3），

$$
 G_N(z)=\frac3{4-z}=\frac34\sum_{k=0}^\infty(1/4)^kz^k.
$$

因此 $P(N=k)=(3/4)(1/4)^k$，几何尾给 $P(N\ge3)=(1/4)^3=1/64$。

</div>

<div data-mb-solution="ch50-ex03-answer" data-mb-for="ch50-ex03">

由（50.2）令 $k=0$，直接得到 $P(N=0)=\mathbb E e^{-\lambda T}=\widetilde T(\lambda)$。函数 $t\mapsto e^{-\lambda t}$ 严格凸，若 $T$ 可积且非退化，Jensen 不等式给 $\mathbb E e^{-\lambda T}>e^{-\lambda\mathbb ET}$。故以均值代入指数会改变结果，只有逗留时间为常数时才相等。

</div>

<div data-mb-solution="ch50-ex04-answer" data-mb-for="ch50-ex04">

命题 50.1 的关键步骤声称：比典型任务后到、又早于它完成的每个任务，都因严格 FCFS 不能先完成而仍留在系统内。若后来任务允许插队、先完成，某些后来到达的任务在典型任务离开前已经离开，此时离开后人数不再等于逗留区间内的后来到达数。此外在某些非 FCFS 规则下，逗留时间本身也可能受后来任务影响，进一步破坏条件 Poisson 关系。

</div>

<div data-mb-solution="ch50-ex05-answer" data-mb-for="ch50-ex05">

固定区间内的批到达次数 $A_b(t)$ 服从均值 $\lambda_b t$ 的 Poisson 分布，每个批恰含二个任务，因此总任务数 $J=2A_b(t)$ 只能取偶数，不可能是非退化的普通 Poisson 分布。生成函数为

$$
 \mathbb Ez^J=\mathbb E(z^2)^{A_b(t)}
  =e^{\lambda_b t(z^2-1)}.
$$

应在适当的批标记模型中重新推导整个任务计数关系，而不是直接代入普通 Poisson 计数。

</div>

## 第五十一章

<div data-mb-solution="ch51-ex01-answer" data-mb-for="ch51-ex01">

$b_1=2,b_2=4,\lambda=1/4$，故 $\rho=1/2$。空系统概率 $1-\rho=1/2$。由（51.3），

$$
 \mathbb EN=\frac12+\frac{(1/4)^2\cdot4}{2(1-1/2)}
           =\frac34.
$$

</div>

<div data-mb-solution="ch51-ex02-answer" data-mb-for="ch51-ex02">

$b_3=8$、$b_2-b_1^2=0$。由（51.4），

$$
 \operatorname{Var}(W)=\frac{(1/4)\cdot8}{3(1/2)}
 +\frac{(1/4)^2\cdot4^2}{4(1/2)^2}
 =\frac43+1=\frac73.
$$

队长方差为 $\mathbb EN+\lambda^2\operatorname{Var}(W)$（服务需求确定，故不增加逗留方差），即 $3/4+(1/16)(7/3)=43/48$。

</div>

<div data-mb-solution="ch51-ex03-answer" data-mb-for="ch51-ex03">

形状二、速率二的 Gamma 变量均值为一，方差为 $1/2$，所以 $b_2=3/2$。定理 51.5 中极限指数均值为 $(3/2)/(2\cdot1^2)=3/4$。平均服务时间同为一的指数服务有 $b_2=2$，极限均值为一；确定服务有 $b_2=1$，极限均值为 $1/2$。Gamma 服务的极限尺度正好介于二者之间。

</div>

<div data-mb-solution="ch51-ex04-answer" data-mb-for="ch51-ex04">

服务二阶矩有限，故由（51.3）平稳人数均值有限。由于 $b_3=\infty$，平衡剩余服务的二阶矩无穷。由推论 51.4，队长的二阶普通矩也无穷；结合有限一阶矩，其方差为无穷大。不能因为平均队长有限就断言队长的波动具有有限方差。

</div>

<div data-mb-solution="ch51-ex05-answer" data-mb-for="ch51-ex05">

平稳人数 $N$ 的生成函数为 $(1-\rho)/(1-\rho z)$，令 $\epsilon=1-\rho$，则对 $s>0$，

$$
 \mathbb E e^{-s\epsilon N}
 =\frac{\epsilon}{1-\rho e^{-s\epsilon}}
 =\frac{\epsilon}{\epsilon+\rho(s\epsilon+o(\epsilon))}
 \longrightarrow \frac1{1+s}.
$$

极限为均值一的指数分布的 Laplace 变换，于零点连续且值为一。这与指数服务满足 $b_2/(2b_1^2)=1$ 的定理 51.5 完全一致。

</div>

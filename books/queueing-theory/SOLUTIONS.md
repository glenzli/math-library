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

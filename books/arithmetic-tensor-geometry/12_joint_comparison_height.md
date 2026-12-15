# 第十七章　射影线的局部读数与绝对高度

若代数点在 $p$ 进处接近一个有理方向，通常用坐标之比的赋值测量接触深度。
这个数无法区分同一个代数坐标的普通提升与乘法提升。第二层的差商可以。
在全局比较时，接触很深的处、占用的频段和无限处的度量还须共同付费。
例如 $t=p^m$ 时，第一层只看见 $m$，第二层还要把乘法提升造成的
差商放进同一评价。对一整列射影方向求和时，这两个深度需要各自截断，
才能与无限处的行列式比较。

## 17.1 一条射影行的前两层

令 $E/\mathbb Q$ 为有限 Galois 扩张，固定有限处 $v\mid p$。
记 $n_v=[E_v:\mathbb Q_p]/[E:\mathbb Q]$ 和 $\nu_v=-\ln|\cdot|_v$。
选 $\mathrm{GL}_2(\mathbb Z)$ 的两行 $\alpha_v,\beta_v$ 作旗基，
先看局部坐标为 $t$ 的射影点 $P=[\alpha_v+t\beta_v]$，其中 $t$ 整。
在第十六章的评价环中，$\widetilde t$ 是 $t$ 的代数提升模 $\xi^2$，
写

$$
\partial t=\theta((\widetilde t-\langle t\rangle)/\xi),\qquad
c=\nu_v(t),\qquad d=\min(c,\nu_v(\partial t)).
$$

当 $t=0$ 时取 $\partial t=0$、$c=d=+\infty$。若换一个括号，
两括号之比在 $1+\xi A$ 内，故 $\partial t$ 的改变量属于
$t\mathcal O_{\mathbb C_p}$，$d$ 保持。换用另一个核生成元，只差单位
因子。后面的局部计算也可以取 $c,d$ 的有限下界，仍有 $d\le c$。

**命题 17.1（孤立槽的枢轴）。** 设频率为 $u>0$，旗权为 $w\ge0$，
置 $x=uw$。沿旗基分别移位 $+x/2,-x/2$。单槽的一阶读数、前两阶的
读数和分别为

$$
I_1(x)=\min(x/2,c-x/2),\qquad
I_2(x)=\min(x,d,2c-x).
$$

若 $c,d$ 取上述真实值的下界，两个公式给相应实际读数的下界。

**证明。** 对有理移位，将槽搬到 $\theta$ 处，用施加移位后的基。
该行在模 $\xi^2$ 中为
$(U,V+\xi ZT_{-x/2})$，其中
$U=T_{x/2}$、$V=\langle t\rangle T_{-x/2}$、$\theta(Z)=\partial t$。
第一层的枢轴为 $r=\min(x/2,c-x/2)$。若选择第一列为枢轴，以
$V/U$ 消去第二列的常数项。新核的两列在下一层的值分别是
$\theta(U)$ 与 $\theta(ZT_{-x/2})$，估值为 $r$、
$\nu_v(\partial t)-r$。若选择第二列，以 $U/V$ 消去第一列常数项，
得到的两项赋值仍是 $r$、$\nu_v(\partial t)-r$。
消元比例整，是因为其两个括号的赋值已按枢轴大小排序。
所以合计为 $r+\min(r,\nu_v(\partial t)-r)$，即
$\min(x,\nu_v(\partial t),2c-x)$。由于
$\min(x,2c-x)\le c$，可将 $\nu_v(\partial t)$ 换成 $d$。
第十六章的移位连续性给出实数情形。若 $t=0$，两层都只读第一列，
合计为 $x$，也符合公式。证毕。

对坐标旗，在 $x_0$ 和 $1/x_0$ 中选局部整元 $t$，于是
$c=|\nu_v(x_0)|$。以下两种情形说明为什么第二层需要记住
不分歧和分歧的差异。

**命题 17.2（局部算例）。** 在不分歧处，当 $t_v=p^m u$、$u$ 为单位，若
$m>0$ 且 $\partial u$ 整，则
$d_v=(m-1)\ln p$ 对 $p\nmid m$ 成立，而 $d_v=m\ln p$ 对 $p\mid m$ 成立。
若 $p$ 为奇数且 $t_v^2=p$，则 $d_v=-\tfrac12\ln p$。

**证明。** 与乘法提升作一次差商，满足
$\partial(p^m u)=mp^{m-1}u+p^m\partial u$，因为 $\partial p=1$。
若 $p\nmid m$，首项的赋值为 $(m-1)\ln p$，严格小于第二项。若 $p\mid m$，
两项赋值均不低于 $m\ln p$，再与 $c_v=m\ln p$ 取最小。对分歧例，择
$\langle p\rangle=\langle t_v\rangle^2$，则
$(\widetilde t_v-\langle t_v\rangle)(\widetilde t_v+\langle t_v\rangle)=\xi$。
取差商的评价得 $1/(2t_v)$，赋值为 $-\tfrac12\ln p$。证毕。

## 17.2 一次试验看见一个区间

考虑固定 $c\ge0,d\le c$。命题 17.1 在一阶时给出的孤立读数为
$I_1(x)=\min\{x/2,c-x/2\}$，在二阶时为 $I_2(x)=\min\{x,d,2c-x\}$，
其中 $x=uw$，$u$ 是频率而 $w\ge0$ 是该处的权。一个权需要对整个频段
有效。对区间 $[1,T]$，取 $du/u^2$ 的归一化频率平均。

**命题 17.3（两层的区间最优）。** 对 $T>1$，

$$
\max_{w\ge0}\frac{\int_1^T I_2(uw)\,du/u^2}{1-1/T}
= d-\frac{(\sqrt{T d_+}-\sqrt{2c-d})_+^2}{T-1}
= b_T(c,d).
$$

**证明。** 若 $d\le0$，$w=0$ 给出恒等于 $d$ 的读数，已经最优。若 $d>0$，
令 $e=2c-d\ge d$。读数与 $d$ 的差为
$(d-uw)_+ +(uw-e)_+$。若 $Td\le e$，可取 $d\le w\le e/T$，两项都为零。
若 $Td>e$，在 $e/T<w<d$ 时积分此差，结果是

$$
d+ e/T-2w+w\ln(Tw^2/(de)).
$$

对 $w$ 的导数为 $\ln(Tw^2/(de))$，故该区间内的最优权是
$w_*=\sqrt{de/T}$。这也是全局最优，因为未积分前的两个正部函数关于 $w$
凸，积分后仍凸。代入并除以 $1-1/T$ 即得式中扣除项。证毕。

## 17.3 全局不等式中的二次型

在每个有限处固定如上的旗基及有限支集的权 $w_v$，在整个频率轴
$(0,\infty)$ 上给定紧支集的阶数阶梯函数 $a(u)\in\mathbb Z_{\ge0}$，
并在其正支集内指定分段常值的标记 $P(u)\in\mathbb P^1(E)$。
记 $dR(u)=du/u^2$、$dB(u)=du/u$。同一 $p$ 倍轨道的频率共用一个输入格，
先按第十六章消去得各处枢轴和，再以 $p^{-s}dR(u)$ 换回原频率。
总得 $D_v^0$。定义

$$
G_v=D_v^0-\tfrac12 C_p^0(a)\qquad (v\mid p).
$$

这是一处的谱收益。第二项正是第十六章共同标量的跨槽接触的一半。
若频率支持的最大值和最小值之比小于 $p$，该处每条轨道至多有一个槽，
所以 $C_p^0(a)=0$。

取无穷度量 $L\in\mathrm{SL}_2(\mathbb R)$，对非零行 $z\in E^2$ 定义

$$
h_L([z])=\frac{1}{[E:\mathbb Q]}\sum_{\sigma:E\hookrightarrow\mathbb C}
                \ln\|\sigma(z)L\|_2
           -\sum_{v\nmid\infty}n_v\min_i\nu_v(z_i).
$$

更换行代表时增加各处的标量乘积公式，其和为零。把质量 $n_vw_v$
放在旗方向 $[\alpha_v]$，把 $a(u)dR(u)$ 均分到 $P(u)$ 的 Galois
共轭。称总质量中任一方向的份额至多 $1/2$ 为**稳定**。

将标记区间分成 $a,P$ 都常值的区间 $I$，令
$T_I=\sup I/\inf I$、$\Gamma_0=\gamma+\ln(2\pi)$（$\gamma$ 为 Euler 常数），
以及 $\mathscr H(T)=[T\ln T-(T-1)\ln(T-1)]/(T-1)$。
令 $\epsilon_{IJ}=1$ 当标记相同，否则为 $-1$。
令 $\eta(u,u')=-1$ 当 $P(u')=cP(u)$ 对所有由复嵌入诱导的共轭 $c$
都成立，其余取 $+1$。二次型为

$$
\begin{aligned}
C_P(a)&=\tfrac12\sum_I a_I^2 R(I)(\mathscr H(T_I)-\Gamma_0)\\
      &\quad-\tfrac12\sum_{\{I,J\}}\epsilon_{IJ}a_Ia_J
                         \int_{I\times J}\frac{dB(u)dB(u')}{|u-u'|},\\
D_P(a)&=\tfrac14\iint \frac{\eta(u,u')\,a(u)a(u')}{u+u'}\,dB(u)dB(u').
\end{aligned}
$$

第一式中的跨区间和每个无序对计一次，第二式在整张二重区域上积分。
变到倒频率 $s=1/u$ 后，两个核分别写成 $ds\,ds'/|s-s'|$
与 $ds\,ds'/(s+s')$。对同标记的相邻两片，分界处奇性可积。
令 $F(x)=x\ln x$，$F(0)=0$，对长度 $b,c$ 的两片，
$\int_0^b\int_0^c(dx\,dy)/(x+y)=F(b+c)-F(b)-F(c)$。
这精确补偿细分带来的对角项变化。因此在常值片内部进一步分段
不会改变两个二次型。

**外部输入（绝对谱高度）。** 在以上稳定条件下，原稿主定理给

$$
\sum_v n_v\bigl(G_v-w_v h_L([\alpha_v])\bigr)
 \le \int a(u)h_L(P(u))\,dR(u)+\tfrac12(C_P(a)+D_P(a)).
$$

原稿进一步证明，若所有标记都非有理，任意处权可用上式，但把旗高度
换成 $\max(h_L([\alpha_v]),-B(a)/2)$，其中 $B(a)=\int a\,dB$。
本章使用外部的乘法树校准、滤过体积比较及其对称幂转移
（原稿 §§5–7，Calibration、Volume comparison、Transfer to the spectral
inequality）。第十六章的局部公式给出了进入该比较的整输入数据。
[绝对谱高度主定理与非有理标记的权重延拓][height-source]

对称幂转移里有一项可以先直接验证。取偶数 $n>0$，用标记行 $\lambda$
和行列式为一的伙伴 $\mu$，在 $\operatorname{Sym}^n E^2$ 中取单项式行
$\lambda^i\mu^{n-i}$。若 $t$ 是整值阶梯函数且 $t\ge a/2$，为这行安排
$q_i=nt+a(i-n/2)$ 层。每一层保留所有阶数至少为该层的行。如果在每层
用另一组基，按从高阶到低阶排列，整个分层数据的换基因子是各层行列式
的乘积：每层对角块是对应基变换，而由较高层进入较低层的项只改变
非对角块。这就解释了滤过体积公式需要逐层行列式。

把 $q_i$ 对二元对称幂的第 $i$ 行权重 $2i-n$ 加权，平移项 $nt$
精确消去：

$$
\sum_i q_i=(n+1)nt,\qquad
\sum_{i=0}^n q_i(2i-n)
 =a\frac{n(n+1)(n+2)}6.
$$

后一式用 $\sum i,\sum i^2$ 即得。局部行变换和无限处度量所需的系数
就是这个立方量级的数。原稿体积转移先令分布于各槽的标记由同一固定行表
实现，再控制行包分散和附加层的代价，最后除以这个系数。仅逐槽选择最优
度量，无法提供那一步所需的共同系数张量。[对称幂单项式旗与转移][height-source]

## 17.4 稳定性与最合适的无限处度量

只看高度的无限处项，相当于一份有限的带权行表 $\{z_i,m_i\}$。
设 $M=\sum_i m_i>0$，$p_i=m_i/M$。实度量时假定行表随复共轭不变。
在两行不平行时连一条边，记 $d_{ij}=|\det(z_i,z_j)|$。
考虑各边非负权 $q_{ij}$，要求其在顶点 $i$ 的入射权和为 $2p_i$。
边只计一次，所以总边权为 $1$。

**命题 17.4（最优度量）。** 可行的 $q$ 存在当且仅当任何一条方向的
总质量至多 $M/2$。在此条件下，

$$
\inf_{L\in\mathrm{SL}_2(\mathbb R)}\sum_i m_i\ln\|z_iL\|_2
 =\frac{M}{4}\max_q\sum_{ij} q_{ij}
       \ln\frac{4p_ip_j d_{ij}^2}{q_{ij}} ,
$$

零权边不计。若某条方向超过半数，左侧为 $-\infty$。同一结论对复的
行列式一度量成立，且可去掉共轭不变性。

**证明。** 一个方向上的点不能同时是同一边的两端，故入射总权至多
$1$，给必要性。反向把圆周按 $p_i$ 分割成弧，同一方向的弧连续安放。
若每个方向的总弧长至多 $1/2$，均匀点和它的对径点几乎必在不同
方向的弧上。无序对的分布给所求的边权。

对实度量，超过半数的唯一重方向由共轭固定，故可把它作实收缩。
将它缩 $e^{-t}$，正交方向扩大 $e^t$，高度主项为
$(M-2m)t$，其中 $m$ 为重方向质量，趋负无穷。复的证明直接用酉坐标。

在稳定情形给定 $L$，令 $b_i=z_iL/\|z_iL\|$，
$S=\sum_i2p_i b_i^*b_i$，并置 $r_{ij}=4p_ip_j|\det(b_i,b_j)|^2$。
迹为 $2$，Cauchy–Binet 给 $\sum_{ij}r_{ij}=\det S\le1$。
对可行 $q$ 用凹对数，有 $\sum q_{ij}\ln(r_{ij}/q_{ij})\le0$。
展开 $\det(b_i,b_j)$、用入射权，右侧的边权目标由此不超过
$4M^{-1}\sum_i m_i\ln\|z_i L\|$。

取趋于有限下确界的度量列。在每一步右乘
$T=(\det S)^{1/4}S^{-1/2}$，行列式为一。
用对数的 Jensen 不等式，按 $2/M$ 归一化后的高度差至多
$\ln(\frac12\operatorname{tr}(T^* S T))=\frac12\ln\det S$。
差又有趋于零的下界，故 $\det S\to1$，进而 $S\to I_2$。
沿子列令 $r_{ij}\to q_{ij}$。恒等式
$\sum_jr_{ij}=4p_i(1-\frac12 b_iS b_i^*)$ 说明极限权满足入射条件。
用这个固定的 $q$ 展开原度量下的
$\sum q_{ij}\ln(q_{ij}/r_{ij})$，由入射权知它是两侧的差。
有正权的边其比值趋于 $1$，故差趋零。证毕。

这个证明也说明临界稳定时可以只取下确界。例如只在两个独立方向各放一半
重量，所有可行边权只能集中在这两点间，公式退化为行列式给出的最小
规范化高度。

## 17.5 单标记的全局两层界

取一个非有理标记 $P=[1:x_0]$，在 $I=[1,T]$ 上设 $a=2$，其余为零。
用标准无穷度量，旗方向均为坐标轴，旗高度为零。记 $q=1/T$、
$\ell=1-q$。由定理 16.2 的分组估计，实际枢轴和至少为孤立各槽之和，
故命题 17.3 的最优权在各处给下界 $\ell b_T(c_v,d_v)$。
用非有理标记版本，可同时取这些最优权。
若 $c_v=d_v=0$ 或 $d_v$ 为负，可取零权，故只需有限支集。

对同一个标记，$C_P,D_P$ 可直接在倒频率的区间 $[q,1]$ 积分。
设 $\varepsilon=-1$ 若 $P$ 全实，其余取 $+1$。设
$D(T)=F(2)-2F(1+q)+F(2q)$，则

$$
\frac{C_P(a)}2=-\Gamma_0\ell-F(q)-F(\ell),\qquad
\frac{D_P(a)}2\le\varepsilon D(T)/2 .
$$

第一式用 $\ell\mathscr H(T)=-F(q)-F(\ell)$。第二式用
$\int_q^1\int_q^1(ds\,ds')/(s+s')=D(T)$。另一方面，两个频率
$z,z/p^j$ 都在 $[1,T]$ 的条件是 $z\in[p^j,T]$，其倒频率区间长
$(p^{-j}-q)_+$。利用 $a=2$ 及 $\sum_{v\mid p} n_v=1$ 得

$$
\tfrac12\sum_v n_v C_p^0(a)
  =2\sum_{p,j\ge1}(\ln p)(p^{-j}-q)_+ .
$$

把这些项代入绝对高度不等式，再除以 $\ell$，便得到

$$
\begin{aligned}
\sum_v n_v b_T(c_v,d_v)&\le 2h_L(P)+K_\varepsilon(T),\\
K_\varepsilon(T)&=-\Gamma_0+
 \frac{-F(q)-F(\ell)+\varepsilon D(T)/2
         +2\sum_{p,j\ge1}(\ln p)(p^{-j}-q)_+}{\ell}.
\end{aligned}
$$

右侧和只有小于 $T$ 的素数幂参与。$T=2,\varepsilon=1$ 得
$K_+(2)<-0.8588$；全实标记用 $T=3,\varepsilon=-1$，只有素数幂 $2$
参与，得 $K_-(3)<-1.3753$。局部最优函数和无限处常数都由有限操作得到。
[单区间的两层比较，原稿 §3.4][height-source]

## 习题

<div data-mb-exercise="spectral-height-weight">

**习题 17.1。** 令 $c=2,d=1,T=3$。命题 17.3 的最优 $w$ 是什么？
若改为 $T=4$，计算 $b_T(c,d)$ 并判断该值是否严格小于 $d$。

</div>

<div data-mb-exercise="spectral-height-balanced-metric">

**习题 17.2。** 三个实单位行分别沿角度 $0,2\pi/3,4\pi/3$，各取质量 $1$。
求命题 17.4 的可行边权与最优总对数长度。

</div>

[height-source]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf

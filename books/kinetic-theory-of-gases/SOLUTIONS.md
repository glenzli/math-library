# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 题解。** 由定义 1.2 的式（1.1），法向速度为 $a$ 和 $3a$ 的分子分别贡献 $\nu a/4$ 和 $3\nu a/4$ 的通量。两种负法向速度都不入射。总通量为 $\nu a$，所以入射分子中法向速度为 $3a$ 的比例为
$$
\frac{3\nu a/4}{\nu a}=\frac34.
$$
两类入射分子的单次法向冲量分别为 $2ma$ 和 $6ma$。将冲量与对应通量相乘后相加，得到
$$
P(\boldsymbol n)=
(2ma)\frac{\nu a}{4}+(6ma)\frac{3\nu a}{4}
=5\rho a^2.
$$
体相中的 $V_n$ 与 $-V_n$ 同分布，且 $\mathbb E[V_n^2]=(a^2+9a^2+a^2+9a^2)/4=5a^2$，有限。因此命题 1.3 的式（1.3）也给出 $P(\boldsymbol n)=5\rho a^2$。体相中两种正法向速度等可能，并不意味着它们在碰撞中等可能。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 题解。** 设 $\boldsymbol n$ 为任意单位法向。每对相反的速度等可能，故 $V_n$ 与 $-V_n$ 同分布。逐项计算得
$$
\mathbb E[V_n^2]
=\frac{2a^2}{6}\sum_{i=1}^3(\boldsymbol e_i\cdot\boldsymbol n)^2
=\frac{a^2}{3},
$$
最后一步使用 $\boldsymbol n$ 为单位向量。二阶矩有限，所以由命题 1.3 的式（1.3），每个法向的压强都是 $\rho a^2/3$。

取一个将 $\boldsymbol e_1$ 转到 $(\boldsymbol e_1+\boldsymbol e_2)/\sqrt2$ 的旋转 $R$。随机向量 $RV$ 取值 $a(\boldsymbol e_1+\boldsymbol e_2)/\sqrt2$ 的概率为 $1/6$，而 $V$ 取该值的概率为零。因此 $RV$ 与 $V$ 不同分布，不满足定义 1.5。这个例子反驳了“所有方向上的压强相同，就能推出体相速度律各向同性”的逆推。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 题解。** 例题 1.9 已验证速度律各向同性且有有限二阶矩。由命题 1.6 的投影结论，对任意单位法向，$V_n$ 都与 $V_1$ 同分布，密度为 $f_\sigma$。按式（1.1），法向速度超过 $b\ge 0$ 的入射通量为
$$
\nu\int_b^\infty x f_\sigma(x)\,dx
=\nu\sigma^2 f_\sigma(b),
$$
其中用了 $xf_\sigma(x)=-\sigma^2 f_\sigma'(x)$ 和 $f_\sigma(x)\to 0$。令 $b=0$，得到总入射通量 $\nu\sigma/\sqrt{2\pi}$。把两项通量相除，得到按碰撞取样时法向速度超过 $b$ 的概率
$$
\frac{f_\sigma(b)}{f_\sigma(0)}
=e^{-b^2/(2\sigma^2)}.
$$

入射速度为 $x>0$ 时，壁面所得法向冲量是 $2mx$。用入射通量归一化，一次碰撞的平均法向冲量为
$$
2m\frac{\int_0^\infty x^2 f_\sigma(x)\,dx}
        {\int_0^\infty x f_\sigma(x)\,dx}
=2m\frac{\sigma^2/2}{\sigma/\sqrt{2\pi}}
=m\sigma\sqrt{2\pi}.
$$
分子中的半轴积分由 $f_\sigma$ 的偶性及例题 1.9 的二阶矩计算得到。把平均冲量乘以总通量，得到 $P=m\nu\sigma^2=\rho\sigma^2$，与例题 1.9 一致。

若 $\sigma=0$，总通量和压强仍有定义，且都为零。此时没有碰撞可供取样，因而按碰撞取样的概率和每次碰撞的平均冲量都没有定义。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 题解。** 例题 1.9 的联合密度 $g(v)$ 只依赖于 $|v|$。对任意 $0\le c<d$，将 $g$ 在 $c<|v|<d$ 的球壳内积分。球坐标的角度积分给出因子 $4\pi$，径向的体积因子为 $s^2\,ds$。因此 $S$ 在 $s>0$ 上的密度为
$$
h(s)=4\pi s^2(2\pi\sigma^2)^{-3/2}e^{-s^2/(2\sigma^2)}
=\sqrt{\frac{2}{\pi}}\frac{s^2}{\sigma^3}e^{-s^2/(2\sigma^2)},
$$
在 $s\le 0$ 可取为零。用 $t=s^2/(2\sigma^2)$ 换元，有 $s^3\,ds=2\sigma^4 t\,dt$，所以
$$
\mathbb E[S]
=\int_0^\infty sh(s)\,ds
=2\sigma\sqrt{\frac{2}{\pi}}\int_0^\infty te^{-t}\,dt
=\sigma\sqrt{\frac{8}{\pi}}.
$$
最后一个积分等于 $1$，可用原函数 $-(t+1)e^{-t}$ 求值。

例题 1.9 给出 $\mathbb E[S^2]=3\sigma^2$。在式（1.5）中用均速的平方代替速率的二阶矩，所得压强与真值之比为
$$
\frac{(\mathbb E[S])^2}{\mathbb E[S^2]}=\frac{8}{3\pi}<1.
$$
这个低估来自取平均与平方的次序：$S$ 不是常量，因而它的方差严格为正。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 题解。** 概率之和为 $3\sum_{k=1}^\infty4^{-k}=3(1/4)/(1-1/4)=1$。旋转保持球面面积，故 $RU$ 与 $U$ 同分布。给定 $S=2^k a$ 后，由独立性，$V$ 的分布就是 $2^k a\,U$ 的分布，仍然旋转不变。对所有 $k$ 按其概率加权，说明 $V$ 满足定义 1.5。

因为 $|U|=1$，所以 $|V_n|\le S$，而
$$
\mathbb E[S]=3a\sum_{k=1}^\infty 2^{-k}=3a.
$$
由式（1.1），总入射通量不超过 $\nu\mathbb E[S]=3\nu a$，因而有限。

压强要用的是正向法向速度的**二阶**积分。对 $U$ 可以使用命题 1.6 的纯数学结论，因为 $U$ 各向同性且 $\mathbb E[|U|^2]=1$。沿任意单位法向，$U_n=U\cdot\boldsymbol n$ 与 $-U_n$ 同分布，且 $\mathbb E[U_n^2]=1/3$，所以 $\mathbb E[(U_n)_+^2]=1/6$。由独立性并按 $S$ 的取值求和，
$$
\mathbb E[(V_n)_+^2]
=\sum_{k=1}^\infty (3\cdot4^{-k})(2^ka)^2\,\frac16
=\sum_{k=1}^\infty\frac{a^2}{2}
=\infty.
$$
此处能用命题 1.3 的式（1.2），因为法向速度的绝对一阶矩有限。它表明压强积分发散。另一方面，$\mathbb E[|V|^2]=\mathbb E[S^2]=\sum_{k=1}^\infty 3a^2=\infty$，所以不能对 $V$ 使用命题 1.6 的有限二阶矩压强结论。这个速度律虽有有限的碰撞次数通量，却不属于有限压强模型。

</div>

## 第二章

[返回第二章正文](02_maxwell_law_and_entropy.md)

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 题解。** 球面均匀分布在逐坐标变号下不变，因此 $\mathbb E[V_i]=0$，而 $\mathbb E[V_1V_2]=-\mathbb E[V_1V_2]=0$，两分量不相关。事件 $|V_1|>R/\sqrt2$ 与 $|V_2|>R/\sqrt2$ 各自包含一个正面积的球面帽，故各自有正概率。但二者不能同时发生，否则 $V_1^2+V_2^2>R^2$，与 $|V|=R$ 冲突。交事件的概率为零而两个概率的乘积为正，所以不独立。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 题解。** 把这两个相互垂直的单位方向补入一组标准正交坐标，取为前两个轴。旋转对称给 $V$ 的联合特征函数 $\Phi(t)=\varphi(|t|)$，其中 $\varphi$ 也是两个坐标共同的边缘特征函数。只用它们相互独立，就有 $\Phi((s,t,0,\ldots,0))=\varphi(s)\varphi(t)$，故 (2.1) 仍成立。后面的正性、连续加法关系和联合特征函数识别，没有用到其他的独立性假设。

若只是坐标置换及单轴变号不变，可取每个坐标独立地以同一概率取 $-1$ 和 $1$。联合规律确实有这些离散对称性，但把头两个坐标的平面转 $45^\circ$ 后，新坐标可能为零，与原来恒取 $\pm1$ 不同。它既不是各向同性，也不是高斯。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 题解。** 法向投影 $n\cdot V$ 是符号对称的，二阶矩为 $\sum_{i=1}^3 n_i^2s_i^2$，因为不同分量的交叉期望为零。由第一章的 (1.3)，壁面压强 $P(n)=\rho\sum_i n_i^2s_i^2$。三个坐标的二阶矩之和为 $3\bar s^2$，所以按上一节定义，匹配的各向同性分布有每坐标方差 $\bar s^2$。

把联合高斯密度的对数展开，三项平方的均值分别为 $s_i^2$，得到
$$
h(f)=\frac12\log\bigl((2\pi e)^3s_1^2s_2^2s_3^2\bigr),\qquad
h(M)-h(f)=\frac12\log\frac{(\bar s^2)^3}{s_1^2s_2^2s_3^2}.
$$
算术平均不小于几何平均，所以差非负，且只有 $s_1^2=s_2^2=s_3^2$ 时为零。这个等号条件也正是三个方向上的压强一致的条件。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 题解。** 换元 $w=cv+b$ 的 Jacobian 行列式绝对值为 $|c|^d$，所以
$$
f^\sharp(w)=|c|^{-d}f((w-b)/c),\qquad
u^\sharp=cu+b,\qquad (\sigma^\sharp)^2=c^2\sigma^2.
$$
在熵积分中作同一换元，利用 $\log f^\sharp(cv+b)=\log f(v)-d\log|c|$（零密度处按规定处理），得到 $h(f^\sharp)=h(f)+d\log|c|$。此式在 $h(f)=-\infty$ 时也成立，因为只加了一个有限常数。匹配的 Maxwell 分布也恰由同一仿射变换得到，其熵增加同一个量。因此两个熵的差额不因平移和速度单位的共同缩放而改变；以相对熵表示时也可由换元直接看出。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 题解。** 两个中心高斯组分分别旋转不变，混合后仍如此。令 $\sigma^2=\alpha a^2+(1-\alpha)b^2$，则每个坐标的二阶矩都是 $\sigma^2$，匹配的 Maxwell 方差为 $\sigma^2I$。在给定选择了哪个组分的条件下两个分量独立，所以
$$
\mathbb E[V_1^2V_2^2]=\alpha a^4+(1-\alpha)b^4,\qquad
\operatorname{Cov}(V_1^2,V_2^2)=\alpha(1-\alpha)(a^2-b^2)^2>0.
$$
匹配的高斯分布其坐标独立，这个协方差应为零；故混合密度与匹配的 Maxwell 密度不同，由定理 2.2 熵严格较低。这里可由两个正高斯组分得到整体上下的指数界，因此两个熵都是有限量。

</div>

## 第三章

[返回第三章正文](03_elastic_collisions_and_boltzmann_h_theorem.md)

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 题解。** $(v-w)\cdot n=3/\sqrt2$，所以要从 $v$ 减去 $(3/2,3/2,0)$，并把同一向量加给 $w$，得到
$$
v'=(3/2,-1/2,0),\qquad w'=(1/2,7/2,0).
$$
前后的和均为 $(2,3,0)$。碰前总平方速率为 $10+5=15$，碰后为 $(9+1+1+49)/4=15$。取 $(G,q)$ 坐标后，线性变换在质心坐标上是恒等，在相对速度坐标上只将法向分量取负，切向各分量不变。因此它的行列式为 $-1$；从 $(G,q)$ 换回 $(v,w)$ 只是线性共轭，行列式不变。这也解释了为什么积分换元使用的是其绝对值 $1$。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 题解。** 当 $w=-v$ 时，碰后总能取任意一对 $(r,-r)$，其中 $|r|=|v|$：若 $r\ne v$，选 $n=(v-r)/|v-r|$ 即可。二次函数为偶函数，所以条件要求 $v^{\mathsf T}Av$ 在单位球面常值。取 $v=e_i$ 得所有对角元都等于同一值 $c$；再取 $v=(e_i+e_j)/\sqrt2$ 得 $A_{ij}=0$，因此 $A=cI$。反过来，$c|v|^2$ 通过总能量守恒满足不变量条件。若在三维取 $\phi(v)=v_1^2$，令 $v=e_1,w=-e_1$，用 $n=(e_1-e_2)/\sqrt2$ 碰到 $(e_2,-e_2)$，两粒的 $\phi$ 之和从 $2$ 变成 $0$，故它不是不变量。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 题解。** 选 $n=e_i$ 时，式 (3.1) 只交换两粒的第 $i$ 个坐标值，不动其他坐标。乘积 $F=f(v)f(w)=\prod_j f_j(v_j)f_j(w_j)$ 不随这个交换改变，所以每个被采样的方向上 $F'=F$，从而 $Q=0$。例如让各 $f_j$ 都是中心高斯但至少有两个方差不同，则 (3.5) 可取指数系数的最大最小值给出两侧界，而这个乘积不是 Maxwell 密度。

定理 3.4 的零耗散分类用的是全单位球面的均匀角测度。它用该测度的全支集将几乎处处成立的 $F'=F$ 升级为每个碰撞方向都成立。离散角选取的支集只有有限个方向，哪怕核在这些方向上都为一，也无法得到其他方向的等式。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 题解。** 由命题 3.3 及定理 3.4 的时间求导条件，$\boldsymbol u=\int vf_t\,dv$ 和 $\int|v|^2f_t\,dv$ 都固定，故 $\sigma^2=d^{-1}(\int|v|^2 f_t\,dv-|\boldsymbol u|^2)$ 固定。令 $M=M_{\boldsymbol u,\sigma}$。因为
$$
D(f_t\|M)=H(f_t)-\int f_t\log M\,dv
$$
且 $\log M=\text{常数}-|v-\boldsymbol u|^2/(2\sigma^2)$，右侧的第二项仅由质量、均值和二阶矩确定，与时间无关。等价地，它的导数为 $\int Q(f_t,f_t)\log M\,dv=0$，由 (3.4) 中碰撞不变量的括号为零得到。第一项的导数由 (3.6) 为 $-\mathcal D(f_t)$，即所求。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 题解。** 用球面均匀测度的变号和置换对称性，有 $\mathbb E_n[n_i n_j]=\mathbf1_{\{i=j\}}/d$，并且四阶单项式只要有一个坐标出现奇数次，期望便为零。设 $a=\mathbb E_n[n_1^4]$、$b=\mathbb E_n[n_1^2n_2^2]$。将第一轴旋到 $(e_1+e_2)/\sqrt2$ 再展开四次方，得到 $a=(2a+6b)/4$，即 $a=3b$。对 $(\sum_i n_i^2)^2=1$ 取期望，得 $da+d(d-1)b=1$，故 $b=1/[d(d+2)]$。逐项展开的结果为
$$
\mathbb E_n[(q\cdot n)n]=q/d,\qquad
\mathbb E_n[(q\cdot n)^2nn^{\mathsf T}]
=\frac{|q|^2 I+2qq^{\mathsf T}}{d(d+2)}.
$$
把 $q'=q-2(q\cdot n)n$ 代入 $q'q'^{\mathsf T}$，应用这两式得到
$$
\mathbb E_n[q'q'^{\mathsf T}-qq^{\mathsf T}]
=-\frac4{d+2}\left(qq^{\mathsf T}-\frac{|q|^2}{d}I\right).
$$
现在在 (3.4) 中逐条目以 $(v-u)(v-u)^{\mathsf T}$ 作测试。由于两粒中心后的质心速度不变，两个二阶张量的和在碰前碰后只差 $2(q'q'^{\mathsf T}-qq^{\mathsf T})$。这个因子 $2$ 与弱式中的 $1/2$ 相消。对独立速度对权重 $f_t(v)f_t(w)$，有 $\mathbb E[qq^{\mathsf T}]=\Sigma_t/2$，因为两个中心速度的交叉均值为零。于是
$$
\dot\Sigma_t=-\frac{2\kappa}{d+2}
 \left(\Sigma_t-\frac{\operatorname{tr}\Sigma_t}{d}I\right).
$$
取迹可得 $\operatorname{tr}\Sigma_t=\operatorname{tr}\Sigma_0$，记 $\sigma^2=\operatorname{tr}\Sigma_0/d$，再解这个常系数方程：
$$
\Sigma_t=\sigma^2I+e^{-2\kappa t/(d+2)}(\Sigma_0-\sigma^2I).
$$
这证明方向间的二阶差按显式指数衰减；只跟踪 $\Sigma_t$ 不能据此判定 $f_t$ 已是高斯，或得到整个分布的收敛速度。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解答。** $u=(1,2,0)^{\mathsf T}$，故 $|u|^2=5$。中心协方差迹为 $6$，总能量密度 $E=\rho(5+6)/2=11\rho/2$。中心二阶矩为 $\Pi=\rho\operatorname{diag}(4,1,1)$，中心 Gaussian 关于 $c\mapsto-c$ 对称，故 $q=0$。代入式（4.2），动量通量为
$$
\rho u\otimes u+\Pi
=\rho\begin{pmatrix}5&2&0\\2&5&0\\0&0&1\end{pmatrix},
$$
能量通量为
$$
Eu+\Pi u
=\rho\bigl(11/2+4,\ 11+2,\ 0\bigr)^{\mathsf T}
=\rho(19/2,13,0)^{\mathsf T}.
$$
中心二阶矩没有计入共同漂移，而两个通量都需要后者。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解答。** 令 $V$ 为随机速度。第一坐标均值是 $2/3-2/3=0$，二阶矩为 $1+(4/3+2/3)=3$。其他两个坐标独立、中心且方差为 $3$，故 $u=0$、$\Pi=3I$。若 $X$ 条件于均值参数 $\mu$ 是 $N(\mu,1)$，则 $\mathbb E[X^3\mid\mu]=\mu^3+3\mu$，所以 $\mathbb E V_1^3=8/3-2/3+3\mathbb E V_1=2$。又由独立性和中心性，$\mathbb E[V_1(V_2^2+V_3^2)]=0$，其他两个分量关于各自的速度符号为奇函数，故
$$
q=\tfrac12\mathbb E[|V|^2 V]=(1,0,0)^{\mathsf T}.
$$
匹配 Maxwell 有相同的 $\rho=1,u=0,\theta=3$，因而也有 $\Pi=3I$，但其 $q=0$。即使知道整个二阶压力张量，也不确定第三阶热流。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解答。** 在周期单元上积分式（4.2）。对任何一个坐标，两端的通量相同而外法向相反，故各散度的积分都为零。于是 $\int\rho\,dx$、$\int\rho u\,dx$、$\int E\,dx$ 的时间导数都是零。对一块边界光滑的固定子区域 $D$，动量则满足
$$
\frac d{dt}\int_D\rho u\,dx=-\int_{\partial D}(\rho u\otimes u+\Pi)n\,dS,
$$
其中 $n$ 是外单位法向。右边的净通量可以非零。碰撞守恒排除了域内的碰撞源，却不能排除分子带着动量穿过 $\partial D$。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解答。** 质量方程给 $D_t\rho=-\rho\nabla_x\cdot u$，压力方程给 $D_t p=-\gamma p\,\nabla_x\cdot u$。两式相除再比较，$D_t(\log p-\gamma\log\rho)=0$，故沿质点运动 $p/\rho^\gamma$ 不变。若以该轨迹进入所给时段的时刻为 $t=0$，散度恒为 $-a$，则沿轨迹有 $\dot\rho=a\rho$、$\dot p=\gamma ap$，从而 $\rho(t)=\rho(0)e^{at}$、$p(t)=p(0)e^{\gamma at}$。这只给定一条轨迹上的变化，不证明存在满足附加要求的全空间压缩流场。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解答。** 由波动方程、初始压力与 $\pi_t(x,0)=-\gamma p_*\partial_x w(x,0)=0$，取
$$
\pi(x,t)=P\cos(kx)\cos(c_skt),\qquad
w(x,t)=\frac{P}{\rho_*c_s}\sin(kx)\sin(c_skt).
$$
第二式也可由 $\rho_*w_t=-\partial_x\pi$ 直接积分得到。它给出 $-\gamma p_*\partial_x w=-Pk c_s\cos(kx)\sin(c_skt)=\pi_t$，因为 $\gamma p_*=\rho_*c_s^2$。质量方程与压力方程相减可见 $r-\pi/c_s^2$ 不随时间改变；所给初值使它为零，所以 $r=\pi/c_s^2$，且 $r_t=-\rho_*\partial_x w$。如只把 $r(x,0)$ 改为另一函数，则 $\pi,w$ 不变，而 $r$ 在上述波动解上加上不随时间变化的初始差。三式与相应初值都满足。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解答。** 质量为 $1$、均值零，中心协方差的迹为 $6$，故匹配 Maxwell 是中心方差 $2I$ 的 Gaussian。由齐次式（5.3）中两项都有零均值，协方差就是两者的线性组合：
$$
\Sigma(t)=2I+e^{-\nu t}\operatorname{diag}(2,-1,-1).
$$
迹恒为 $6$，故总能量恒为 $3$。尽管初态并非各向同性，初态与目标都关于 $v\mapsto-v$ 对称，凸组合仍保持这一性质，所以奇次中心热流始终为零。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解答。** 对三维中心 Gaussian，若坐标方差为 $\theta$，则 $\mathbb E|V|^2=3\theta$、$\mathbb E|V|^4=3(3\theta^2)+6\theta^2=15\theta^2$，因为平方平方展开包含三个单坐标四阶矩和三个两坐标交叉项的两倍。初始二阶矩为 $(3+9)/2=6$，初始四阶矩为 $(15+135)/2=75$。匹配 Maxwell 的方差为 $2$，故二阶矩同为 $6$、四阶矩是 $60$。式（5.3）遂给
$$
\int |v|^2 f_t\,dv=6,\qquad
\int |v|^4 f_t\,dv=60+15e^{-\nu t}.
$$
前者由碰撞守恒限制住了，后者只受到所选的松弛动力学约束，仍向目标变化。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解答。** 写标准 Gaussian 均值为 $\mathbb E_*$，令 $R(v)=|v|^2$。对 $\nabla_v\cdot(v R^j M_*)$ 积分，边界项由 Gaussian 衰减消失，得到
$$
\mathbb E_* R^{j+1}=(d+2j)\mathbb E_*R^j\qquad(j\ge0).
$$
因此 $\mathbb E_*R=d$、$\mathbb E_*R^2=d(d+2)$、$\mathbb E_*R^3=d(d+2)(d+4)$。三道待投影函数的各线性系数都因奇偶性取零。对 $v_1^2$，常数系数为 $1$，由坐标对称性 $\mathbb E_*[v_1^2 R]=\mathbb E_*R^2/d=d+2$，故 $\langle v_1^2,C\rangle_*=2$，从而 $P(v_1^2)=1+C/d=R/d$。对 $v_1^2-v_2^2$，交换两坐标使常数与 $C$ 系数都变号，故投影为零。最后 $R^2$ 的常数系数为 $d(d+2)$，$C$ 内积为 $\mathbb E_* R^3-d\mathbb E_*R^2=4d(d+2)$，所以
$$
P(|v|^4)=d(d+2)+2(d+2)(|v|^2-d).
$$

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解答。** $Pg=0$ 意味着所有三个矩的初始改变都为零，故精确齐次解是 $f_t=M_*(1+\varepsilon e^{-\nu t}g)$。对 $|s|\le1/2$，有 $(1+s)\log(1+s)-s=s^2/2+O(|s|^3)$，余项常数可由这个区间上的三阶导数界保证。代入 $s=\varepsilon e^{-\nu t}g(v)$ 并乘 $M_*$ 积分，得
$$
D(f_t\|M_*)=\frac{\varepsilon^2}{2}e^{-2\nu t}\|g\|_*^2
 +O\!\left(|\varepsilon|^3e^{-3\nu t}\int |g|^3 M_*\,dv\right).
$$
一般估计只要求相对熵有限，不要求密度比逐点接近 $1$；此处的二倍速率是小扰动下二次主项的速率，不是整个非线性相对熵对任意初值恒等的速率。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 解答。** 初值的速度依赖是 $v_2$，在守恒投影空间内，故 $(I-P)g_0=0$。由线性方程，
$$
\partial_tg(0)=-v\cdot\nabla_xg_0=k\sin(kx_1)v_1v_2.
$$
$v_1v_2$ 与 $1$、每个线性坐标、$C$ 都正交，可以对两个 Gaussian 坐标取奇偶性；它的加权平方范数为 $\mathbb E_*[v_1^2v_2^2]=1$。因此 $(I-P)\partial_tg(0)$ 就是上述非零项。由范数可微和投影有界，$(I-P)g(t)=t(I-P)\partial_tg(0)+o(t)$ 于时空使用的 $L^2(dx\,M_*dv)$（对空间归一化积分）。取范数平方，并用 $\int\sin^2(kx_1)\,dx=1/2$，得到
$$
\int\|(I-P)g(x,\cdot,t)\|_*^2\,dx=\frac{k^2}{2}t^2+o(t^2).
$$
这说明初始熵型范数没有碰撞耗散，也不能保证之后仍一直没有。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 解答。** 齐次时空间导数都为零。相加得 $f_++f_-=a+b$，作差得 $\partial_t(f_+-f_-)=-\nu(f_+-f_-)$，初值差为 $a-b$。因此
$$
f_\pm(t)=\frac{a+b}{2}\pm\frac{a-b}{2}e^{-\nu t},\qquad
j(t)=v(a-b)e^{-\nu t}.
$$
左右两群分别以 $\nu/2$ 的速率向另一群转移，作差后两个方向对差的影响同号，所以差和通量的衰减率是 $\nu$，是单粒子换向率的两倍。两群始终非负，因为两式都可写成 $a,b$ 的凸组合。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解答。** 令 $\gamma=\nu/2$，写 $\rho(t,x)=\rho_*+\eta d(t)\cos(kx)$。通量平均由初值为零一直为零，用第一条 (6.3) 得 $j=-(\eta/k)d'\sin(kx)$。密度系数满足 $d''+2\gamma d'+v^2 k^2d=0$，初值 $d(0)=1,d'(0)=0$。当 $vk>\gamma$，设 $\Omega=\sqrt{v^2k^2-\gamma^2}$，则
$$
d(t)=e^{-\gamma t}\bigl[\cos(\Omega t)+(\gamma/\Omega)\sin(\Omega t)\bigr],\qquad
j(t,x)=\eta v^2k\,e^{-\gamma t}\frac{\sin(\Omega t)}{\Omega}\sin(kx).
$$
当 $vk=\gamma$，重根解给 $d(t)=e^{-\gamma t}(1+\gamma t)$，对应 $j(t,x)=(\eta\gamma^2/k)t e^{-\gamma t}\sin(kx)$。两式的初值均正确。分别求 $d'$ 和 $d''$ 即可核对第一条 (6.3)；第二条化为同一个 $d$ 的二阶方程，所以也满足。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解答。** 初始 $f_{\pm,0}=(\rho_*\pm (j_*/v)\sin(kx))/2$，给定振幅保证非负。写 $\rho=\rho_*+d(t)\cos(kx)$，由 $\partial_t\rho=-\partial_xj$ 得 $d(0)=0,d'(0)=-k j_*$。两根 $\lambda_\pm=-\nu/2\pm\sqrt{\nu^2/4-v^2k^2}$ 不同，因此
$$
d(t)=-k j_*\,\frac{e^{\lambda_+t}-e^{\lambda_-t}}{\lambda_+-\lambda_-}.
$$
它确有要求的初值，并满足该模态的二阶方程。配上 $j=-d'(t)\sin(kx)/k$ 即恢复初始通量并满足两条 (6.3)。在 $t=0$ 的导数已经非零，所以一开始均匀的密度立即产生非均匀成分；初始的通量分布本身提供了这个变化。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 解答。** 乘第一条 (6.3) 以 $v^2\rho$、乘第二条以 $j$ 后相加并积分，
$$
\frac{d}{dt}\left(\tfrac12\int(v^2\rho^2+j^2)\,dx\right)
=-v^2\int\partial_x(\rho j)\,dx-\nu\int j^2\,dx=-\nu\int j^2\,dx .
$$
若初值 $j=0$ 而 $\rho$ 不常，例如 $\rho=1+\tfrac12\cos(2\pi x/L)$，在初始瞬间能量导数为零，但 $\partial_t j=-v^2\partial_x\rho$ 不恒为零，故非稳态。若在一段正长度时间区间中能量恒定，连续性及上式给整个区间里 $j=0$。再用动量式得 $\partial_x\rho=0$，用连续性方程得 $\partial_t\rho=0$，于是确为均匀平衡。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 解答。** 取差 $g_\pm$，其初值在 $[a,b]$ 为零。令 $T_*=(b-a)/(2v)$。在指定锥内的 $(t,x)$，(6.2) 的根据坐标 $x\mp vt$ 属于 $[a,b]$。对每个 $0\le s\le t$，有
$$
x\mp v(t-s)\ge a+vt-v(t-s)=a+vs,\qquad
x\mp v(t-s)\le b-vt+v(t-s)=b-vs.
$$
因此积分所访问的点都还在同一锥内。设 $M$ 是该闭锥上两个差场绝对值的最大值，连续性和紧性保证有限。用 (6.2) 估计，锥中任何点的绝对值都不大于 $(1-e^{-\nu t/2})M\le(1-e^{-\nu T_*/2})M$，取最大值后只能 $M=0$。若 $a=b$，锥退化为初始一点，结论由初值直接得到。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解答。** 链式法则给 $\partial_t f^\varepsilon=\varepsilon^{-2}\partial_s f$、$\partial_x f^\varepsilon=\varepsilon^{-1}\partial_X f$，故将原式整体乘 $\varepsilon^{-2}$，输运系数成为 $\pm v/\varepsilon$、松弛系数成为 $\nu/(2\varepsilon^2)$，即 (7.1)。相加得到 $\rho_t^\varepsilon+J_x^\varepsilon=0$。作差乘 $v/\varepsilon$ 得 $J_t^\varepsilon+(v^2/\varepsilon^2)\rho_x^\varepsilon=-(\nu/\varepsilon^2)J^\varepsilon$。跟第六章一样求 $\rho^\varepsilon$ 的第二次时间导数并代回，
$$
\varepsilon^2\rho^\varepsilon_{tt}+\nu\rho^\varepsilon_t=v^2\rho^\varepsilon_{xx}.
$$
原周期 $L_0$ 在 $X$ 中，所以当 $x$ 增加 $\varepsilon L_0$，$x/\varepsilon$ 恰好增加 $L_0$。因而新解以 $\varepsilon L_0$ 为周期；若想由此得到固定的宏观周期 $L$，可从微观周期 $L/\varepsilon$ 出发。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解答。** 由密度与通量的线性关系，该选择唯一：
$$
f_{\pm,0}^\varepsilon=\frac12\left(\rho_0\mp\frac{\varepsilon D}{v}\rho_0'\right).
$$
逐点相加给 $\rho_0$，相减乘 $v/\varepsilon$ 给 $-D\rho_0'$。若 $M=\|\rho'_0\|_\infty>0$，充分条件是 $0<\varepsilon\le mv/(DM)$，因为此时待减项的绝对值不超过 $m$。若 $M=0$，左右初始密度都是 $\rho_0/2$，对任意 $\varepsilon$ 都非负且已匹配零通量。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解答。** 令 $z=4\varepsilon^2v^2k^2/\nu^2\in(0,1)$。将慢根分母提出 $\nu$，得到
$$
-\lambda_{\mathrm{slow}}-Dk^2
=Dk^2\left(\frac{2}{1+\sqrt{1-z}}-1\right)
=Dk^2\frac{z}{(1+\sqrt{1-z})^2}.
$$
右端在 $0$ 与 $Dk^2z=4\varepsilon^2v^4k^4/\nu^3$ 之间。这个估计仅给固定 $k$ 的 $O(\varepsilon^2)$，因常数含 $k^4$，而且根为实的前提也随 $k$ 变化。它不能直接用作全频一致的时间误差估计。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解答。** 热解为 $\rho(t,x)=\rho_*+Ae^{-Dk^2t}\cos(kx)$，从而 $J^0=DkAe^{-Dk^2t}\sin(kx)$，$\partial_tJ^0=-D^2k^3Ae^{-Dk^2t}\sin(kx)$。由 $\int_0^L\sin^2(kx)\,dx=L/2$ 并积分时间指数，
$$
\int_0^T\|\partial_tJ^0(t)\|_2^2\,dt
=\frac{L A^2 D^3 k^4}{4}\left(1-e^{-2Dk^2T}\right).
$$
初值完全匹配，$\mathcal E(0)=0$；定理 7.1 的证明给 $\tfrac12v^2\|\rho^\varepsilon(T)-\rho(T)\|_2^2\le \varepsilon^4/(2\nu)$ 乘刚算出的积分。因此上界为
$$
\|\rho^\varepsilon(T)-\rho(T)\|_2
\le \frac{\varepsilon^2 |A|D^{3/2}k^2\sqrt L}{2v\sqrt\nu}
\sqrt{1-e^{-2Dk^2T}}.
$$
这一表达式在 $T=0$ 时为零，且对大时间有统一上界。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解答。** 初值空间齐次，解保持齐次，$\rho^\varepsilon=\rho=\rho_*$、$J^0=0$。$J^\varepsilon$ 由第二条 (7.2) 纯指数衰减，
$$
J^\varepsilon(t)=\frac{v\alpha}{\varepsilon}e^{-\nu t/\varepsilon^2},\qquad
\int_0^T\|J^\varepsilon(t)\|_2^2\,dt
=\frac{Lv^2\alpha^2}{2\nu}\left(1-e^{-2\nu T/\varepsilon^2}\right).
$$
在固定 $T>0$ 时，积分趋于非零常数 $Lv^2\alpha^2/(2\nu)$。但是任意固定 $t_0>0$ 后，$|J^\varepsilon(t)|$ 的上界 $(v|\alpha|/\varepsilon)e^{-\nu t_0/\varepsilon^2}$ 趋于零。因此通量没有在包含零时刻的 $L^2$ 区间上强收敛，却在每个避开初始时刻的时间区间上一致收敛到零。这和密度本来就等于热解并不矛盾。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 解答。** 由 $\pi_1 a=\pi_2 b$ 与 $\pi_1+\pi_2=1$ 得 $\pi=(b,a)/(a+b)$，故速度均值是 $(ba-ab)/(a+b)=0$。矩阵 $Q$ 的非零特征值为 $-(a+b)$；这里的速度向量本身就在那个特征方向上。其方差为 $(b a^2+a b^2)/(a+b)=ab$，所以
$$
D=\langle v,(-Q)^{-1}v\rangle_\pi=\frac{ab}{a+b}.
$$
$v$ 的方差和衰减速率同时参与了这个系数。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 解答。** 平均速度为零，$(-Q)^{-1}$ 在零均值向量上乘 $1/\lambda$。因此
$$
D=\frac1{2\lambda}\left[
\binom10(1,0)+\binom11(1,1)\right]
=\frac1\lambda\begin{pmatrix}1&1/2\\1/2&1/2\end{pmatrix}.
$$
两坐标的长时方差除以 $2t$ 后分别趋于 $1/\lambda$、$1/(2\lambda)$，而互协方差除以 $2t$ 后趋于 $1/(2\lambda)$，非零。矩阵在给定坐标下并非对角，不能把“每个速度的正负成对”当成“坐标之间不相关”。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 解答。** 两组速度均值为零，加权平方范数均为 $2/3$。直接乘矩阵得 $Qv=-v$、$Q\widetilde v=-3\widetilde v$。因此两个相关函数分别是 $(2/3)e^{-t}$ 与 $(2/3)e^{-3t}$，积分得 $D=2/3$ 与 $\widetilde D=2/9$。虽然在一个时刻看到的方差完全相同，第二组更快落入不相关的状态，长时位移的扩散就较慢。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 解答。** 平稳相关为 $\sigma^2e^{-\lambda s}$。由 (8.3)，
$$
\operatorname{Var}X_t
=2\sigma^2\int_0^t(t-s)e^{-\lambda s}\,ds
=2\sigma^2\left(\frac{t}{\lambda}-\frac{1-e^{-\lambda t}}{\lambda^2}\right).
$$
短时展开 $1-e^{-\lambda t}=\lambda t-\lambda^2t^2/2+O(t^3)$，得到 $\sigma^2t^2+O(t^3)$，即先近似按初速度运动。长时为 $2(\sigma^2/\lambda)t+O(1)$，其线性系数是 $2D$，符合协方差极限。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 解答。** 线性变换后的速度仍是零均值。由 (8.2) 的胞问题是线性的，每个新速度分量的解就是按 $A$ 的该行将旧解线性组合。因此新张量为 $A D A^{\mathsf T}$；也可从位移本身变成 $A X_t$ 后立即看出协方差的同样变换。新空间的方向 $u$ 的扩散量是 $(A^{\mathsf T}u)^{\mathsf T}D(A^{\mathsf T}u)$。投影到一根轴时，只读出老张量在对应方向的二次型；若原速度在那根轴上恒无分量，投影仍没有扩散。一般矩阵变换的张量秩也不会超过原秩。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 解答。** $V_k\mathbf1=(ck,-ck)$，故 $w_k=(ck,-ck)/\lambda$。两个状态中 $V_kw_k$ 都为 $c^2k^2/\lambda$，因而 $D_k=c^2k^2/\lambda$、$c_k=0$。把这些代入慢模残差式得 $i\varepsilon r(t)D_k w_k$，其固定频率范数为 $O(\varepsilon)|r_0|$。扩散方程的系数正是 $c^2/\lambda$，与第八章“速度方差除以速率”一致。这里的 $\lambda$ 是零均值模衰减率，若把单向翻转率写成 $\eta$，这个 $\lambda$ 就是 $2\eta$。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 解答。** 零频的 $V_0=0$，$D_0=0$，故没有输运或扩散衰减。真解精确为
$$
z^\varepsilon_0(t)=r_0\mathbf1+e^{tQ/\varepsilon^2}g_0 .
$$
密度模恒为 $r_0$；初层始终零均值，范数至多是 $e^{-\gamma t/\varepsilon^2}\|g_0\|_\pi$。所以全空间总质量守恒并不要求初始各个速度的质量比例已经平衡。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 解答。** 设初值的频率集合为有限集 $K$；方程不混合不同空间频率，所以其他模始终为零。用 (9.5) 分别控制每个模，再由 Parseval 等式平方相加，得到
$$
\sup_{0\le t\le T}\|f^\varepsilon-\rho\mathbf1-e^{tQ/\varepsilon^2}(I-P)f_0\|_2
\le \varepsilon\left(\max_{k\in K}C_{k,T}\right)\|f_0\|_2 .
$$
常数可对有限集取最大；一般 $L^2$ 初值的频率不有界，不能假定 $C_{k,T}$ 对全格点有同样的上界。定理证明用的是先截断、再让尾部变小，所以给出收敛，但没有由此给所有初值统一的线性速率。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 解答。** 第二方向的速度向量恒为零，故对应胞问题的解为零，由 (8.2) 得 $D_{21}=D_{12}=D_{22}=0$。初始只依赖 $x_2$ 时，仅有 $k=(0,k_2)$ 模，此时 $V_k=0$。因此各点的真演化只是 $e^{tQ/\varepsilon^2}f_0(x_2)$，其速度平均始终是原来的 $\rho_0(x_2)$；不会产生别的空间频率。式 (9.6) 的右边对这类函数也恒为零，正好给出同一个不变密度。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 解答。** 链式法则给 $\partial_t g^\varepsilon=(\partial_t f^\varepsilon)+\varepsilon^{-1}\bar v\cdot\nabla f^\varepsilon$，各项都在移动后的坐标取值，而速度碰撞 $Q$ 与平移交换。因此新方程的输运速度是 $v_i-\bar v$，均值为零。旧坐标中，第 $k$ 个密度模是移动坐标里的该模乘上 $e^{-ik\cdot\bar v\,t/\varepsilon}$。若 $k\cdot\bar v\ne0$，且该模极限在某固定 $t>0$ 非零，就可沿两列趋零的 $\varepsilon$ 分别使相位为 $1$ 与 $-1$，旧坐标的模态没有极限。先扣除快速平移是这类问题中真实的模型选择，不是记号上的装饰。

</div>

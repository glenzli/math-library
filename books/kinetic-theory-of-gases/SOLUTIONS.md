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


## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**解。** 此时 $g=0,\ J=0$，所以 $\operatorname{Re}\langle z,Qz\rangle_\pi=0$，普通能量导数为零。但（10.1）给 $J'=-ir\alpha m$，因此 $\operatorname{Re}(i\overline mJ)$ 的导数为 $r\alpha|m|^2$。故修正能量导数是 $-\eta\chi(r)\alpha|m|^2<0$。修正项记录到此时虽无微观偏差，输运却正在产生它。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**解。** 取 $f_i(x)=1+\tfrac12\cos(k_*\cdot x)$ 对所有 $i$ 相同。它非负且非恒定，碰撞项因 $Q\mathbf1=0$ 恒为零；输运项是 $-\tfrac12(v_i\cdot k_*)\sin(k_*\cdot x)$，也为零。谱隙只耗散与 $\mathbf1$ 正交的速度分量，而这个状态对每个位置都恰在常数速度子空间内，故谱隙不能排除它。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**解。** 波数为 $2\pi k/L$，$k\in\mathbb Z^d$，最小非零长度是 $r_{\min}=2\pi/L$。$\chi(r)$ 随 $r$ 增加，所以非零模式的统一指数速率可取 $(2/3)c_0(2\pi/L)^2/[1+(2\pi/L)^2]$，前因子 $\sqrt3$ 不变。零波数上的微观部分至少以 $\gamma$ 衰减，不会降低这个速率，因 $c_0\le\gamma/2$。固定速度与碰撞数据，这个保证的速率在 $L\to\infty$ 时与 $L^{-2}$ 同阶；它不是对各个模型实际最慢衰减率的精确刻画。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**解。** 输运矩阵是反自伴的，故 $(\|z\|_\pi^2)'=2\operatorname{Re}\langle z,Qz\rangle_\pi\ge-2\|Q\|_{\pi\to\pi}\|z\|_\pi^2$，积分并开平方得到下界。固定 $t>0$，取一个频率为 $k$ 的初值，归一化为 $L^2$ 范数一。演化不产生别的频率，故时刻 $t$ 的 $H^s$ 范数至少为 $(1+|k|^2)^{s/2} e^{-\|Q\|_{\pi\to\pi}t}$。让 $|k|\to\infty$ 就否定了有界性。这不妨碍所有非零模式随时间统一衰减，只是否定额外的空间平滑。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**解。** 平均速度为零，协方差 $\Sigma=\operatorname{diag}(v^2/2,w^2/2)$，故最大可用下界 $a_*=\min(v^2,w^2)/2$，在较小速度的坐标方向取到。因为 $P$ 为正交投影，$Q$ 在零均值部分为 $-\gamma I$，范数为 $\gamma$。第八章定义的泊松方程 $-Q u=v_{\mathrm{coord}}$ 在该子空间上给 $u=v_{\mathrm{coord}}/\gamma$，所以扩散张量为 $\Sigma/\gamma$。减小任一坐标方向的速度会使该方向的方差与扩散系数同时变小，统一下界由较弱者决定。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**解。** $D=1,\ell_\varepsilon=\varepsilon$，故斜率是 $-2/(1+2\varepsilon)$，通量 $j_\varepsilon=2/(1+2\varepsilon)$。两群密度为 $f_+(x)=1-x/(1+2\varepsilon)$、$f_-(x)=(1-x)/(1+2\varepsilon)$；在 $[0,1]$ 都非负，且 $f_+(0)=1,f_-(1)=0$。均匀差是 $\|\rho_\varepsilon-\rho_D\|_\infty=2\varepsilon/(1+2\varepsilon)$，由（11.5）或直接相减得到。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**解。** 从（11.4），$\rho_\varepsilon(-\ell_\varepsilon)=2a$，由 $m_\varepsilon(L+2\ell_\varepsilon)=2(b-a)$ 得 $\rho_\varepsilon(L+\ell_\varepsilon)=2b$。通量为
$$
j_\varepsilon=\frac{2(a-b)}{L/D+2\ell_\varepsilon/D}
              =\frac{2(a-b)}{L/D+2\varepsilon/v}.
$$
于是体内阻力是 $L/D$，两端分别增加 $\ell_\varepsilon/D=\varepsilon/v$。当 $a=b$ 通量为零，公式仍成立，不需把零通量当除数。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**解。** 左端由（11.3）得 $j=(v/\varepsilon)(2a-\rho)$，将其及时间导数代入（11.2），得 $(\varepsilon^2\partial_t+\nu)(\rho(t,0)-2a(t))=\varepsilon v\,\rho_x(t,0)$。右端 $j=(v/\varepsilon)(\rho-2b)$，所以 $(\varepsilon^2\partial_t+\nu)(\rho(t,L)-2b(t))=-\varepsilon v\,\rho_x(t,L)$。若数据与解均静态，左端是 $\rho(0)-\ell_\varepsilon\rho_x(0)=2a$，右端是 $\rho(L)+\ell_\varepsilon\rho_x(L)=2b$，和命题符号一致。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**解。** 写 $k=\pi/L$。端点导数是 $B k e^{-D k^2t}$ 和 $-B k e^{-D k^2t}$，平方相加为 $2B^2 k^2 e^{-2D k^2t}$。所以边界积分为 $(B^2/D)(1-e^{-2D k^2t})$，在 $t>0,B\ne0$ 时严格为正，且永不超过 $B^2/D$。它看的是端点的梯度，不是两个给定端点值之间的差。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**解。** 周期边界上输运分部积分没有边界通量。定理的其余代数不变，故 $E_{\rm err}(t)\le E_{\rm err}(0)+\ell_\varepsilon^2\varepsilon^2\int_0^t\|u_{tx}\|_2^2ds/(4\nu)=O(\varepsilon^4)$。与修正态 $f_{\pm,\mathrm{app}}$ 比较的全状态 $L^2$ 误差因而为 $O(\varepsilon^2)$，总密度误差同样。若改与未修正的 $u/2$ 各分量比较，$\ell_\varepsilon u_x/2$ 自身一般是 $O(\varepsilon)$，不能说该全状态也达到二阶。开端点估计统一留下了 $O(\varepsilon)$ 的边界能量注入，故其平方根口径的保证较弱。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**解。** 对充分小的 $\varepsilon$ 反射比例合法，且
$$
\kappa_\varepsilon=\frac{vc\,\varepsilon^{\alpha-1}}{2-c\varepsilon^\alpha}
\sim \frac{vc}{2}\varepsilon^{\alpha-1}.
$$
所以 $\alpha<1$ 时趋于无穷，通量有界时强制端点密度贴到储库；$\alpha=1$ 给有限非零 Robin 交换；$\alpha>1$ 时系数趋零，端点密度差有界时通量趋零。这些从系数到读数的推断都按所列条件使用，不是单凭尺度就已证明抛物极限。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**解。** 需 $0<\varepsilon\le1/2$，取 $r_0=(1-2\varepsilon)/(1+2\varepsilon)$、$r_L=(1-\varepsilon)/(1+\varepsilon)$。因 $D=1$，稳态 $j=3/(1+1/2+1)=6/5$，$\rho(x)=12/5-6x/5$。左侧 $2(\rho(0)-3)=-6/5$，正好等于 $-j$；右侧 $\rho(1)-0=6/5$，等于 $j$。左侧补入、右侧流出，符号相反但符合同一个向外通量约定。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**解。** 左端全反射强制 $j(0)=0$；稳态时处处通量相同，所以 $j=0$、密度常值。右端交换系数正，零通量要求这个常值为 $g_L$。若两端全反射，积分 $\rho_t=-j_x$ 给总质量 $\int_0^L\rho dx$ 恒定，因此与给定初态质量相容的常值稳态只能是其空间平均。没有在此证明从任意初态都会趋于这个稳态。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**解。** 相减得 $n_b z=\kappa_{\varepsilon,b}w+(\kappa_{\varepsilon,b}-\kappa_b)(u-g_b)$。在能量式中，主要的边界耗散为 $\kappa_{\varepsilon,b}|w|^2$；其余边界积分绝对值至多
$$
\frac12\int_0^T\!\kappa_{\varepsilon,b}|w|^2ds+
\frac12\int_0^T\!
\frac{|\kappa_{\varepsilon,b}-\kappa_b|^2}{\kappa_{\varepsilon,b}}|u-g_b|^2ds.
$$
小 $\varepsilon$ 时分母有正下界，前项吸收进耗散，后项为 $O(\varepsilon^2)$。于是即使内源和初值都准备到 $O(\varepsilon^4)$，这条能量界也只能直接给 $O(\varepsilon)$ 的密度误差。若参考系数为零，则不能照搬用于分母的正下界。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**解。** 由于 $w(0)=0$ 而 $\|z(0)\|_2=O(1)$，$E(0)=O(\varepsilon^2)$。能量式因此给 $\sup_{t\le T}\|w(t)\|_2=O(\varepsilon)$；这个上界本身不是最优性断言。若要让同一能量方法给 $O(\varepsilon^2)$，可准备 $\|w(0)\|_2=O(\varepsilon^2)$ 与 $\|z(0)\|_2=O(\varepsilon)$，它们恰使两项能量都为 $O(\varepsilon^4)$。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**解。** 由例 13.3，$M'(x)=(L-2x)/(2D)$。因此 $H_+(x)-H_-(x)=2\ell_\varepsilon M'(x)=(\varepsilon/v)(L-2x)$。起始方向等概率时只剩 $M(x)$；再对均匀位置平均，$\tfrac1L\int_0^L x(L-x)/(2D)\,dx=L^2/(12D)$，故期望为 $L^2/(12D)+L/(2\kappa)$。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**解。** 对时间问题，$D M''=-1$ 与左侧零导数推出 $D M'=-x$。右端 $D M'(L)+\kappa_L M(L)=0$ 给 $M(L)=L/\kappa_L$，所以
$$
M(x)=L/\kappa_L+(L^2-x^2)/(2D).
$$
对吸收地点问题，左侧零导数与 $M''=0$ 使 $M$ 常值；右侧边界要求 $M-1=0$，故它恒为一，方向修正也为零。左端没有吸收概率，且命题 13.1 已保证最后必被吸收。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**解。** 写 $\xi=D/\kappa$，方向平均概率为 $M(x)=(x+\xi)/(L+2\xi)$。在中点 $M=1/2$，斜率为 $1/(L+2\xi)$，故两个答案为
$$
H_+(L/2)=\frac12+\frac{\ell_\varepsilon}{L+2\xi},\qquad
H_-(L/2)=\frac12-\frac{\ell_\varepsilon}{L+2\xi}.
$$
空间反射把左右互换并翻转初始速度，所以两概率互补；它不会要求有给定朝向的单条概率都等于 $1/2$。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**解。** $\kappa_b=v/\varepsilon$，所以 $D/\kappa_b=\ell_\varepsilon=O(\varepsilon)$。吸收时间的平均式为 $x(L-x)/(2D)+L\varepsilon/(2v)$，概率的平均式为 $(x+\ell_\varepsilon)/(L+2\ell_\varepsilon)$。两者的空间导数在固定区间一致有界，方向修正 $\pm\ell_\varepsilon M'$ 为 $O(\varepsilon)$。令 $\varepsilon\downarrow0$，即得所列两个极限。这是由精确后向边界值公式推得，不需要先假设某种路径极限。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**解。** $D=1,\ell_\varepsilon=\varepsilon$。对时间问题，写 $M=-x^2/2+c x+d$。左条件给 $c=2d$，右条件给 $-1+c+(-1/2+c+d)=0$，解得 $c=3/5,d=3/10$。故 $M(1/4)=67/160$、$M'(1/4)=7/20$，两个时间为 $67/160\pm7\varepsilon/20$。对右端概率，方向平均是 $(x+1/2)/(1+1/2+1)$，所以在 $x=1/4$ 分别为 $3/10\pm 2\varepsilon/5$。两个正号都对应正速度；它在本位置比负速度更容易去右侧，但不保证更快吸收，因为右墙比左墙反射更强。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**练习 14.1 题解。** 一个换向时刻在 $[0,t]$ 均匀；不论从哪个方向出发，正速时长占比都均匀在 $[0,1]$。位移因此均匀在 $[-vt,vt]$，条件密度是 $1/(2vt)$，而该事件概率为 $e^{-\lambda t}\lambda t$，故无条件贡献为 $e^{-\lambda t}\lambda/(2v)$。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**练习 14.2 题解。** 正速起始的三段方向为正、负、正，所以 $Y$ 密度是 $2y$，其均值为 $2/3$，$X_t$ 均值为 $vt/3$。若负速起始则密度变为 $2(1-y)$，两者等权后恰均匀，位移均值为零。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**练习 14.3 题解。** 若 $s\le r$，$\epsilon_s\epsilon_r=(-1)^{N_r-N_s}$，由 Poisson 生成函数其期望为 $e^{-2\lambda(r-s)}$。等权初态下速度均值为零，所以
$$
\operatorname{Var}X_t=2v^2\int_0^t(t-u)e^{-2\lambda u}\,du
=v^2\left(\frac{t}{\lambda}-\frac{1-e^{-2\lambda t}}{2\lambda^2}\right).
$$
短时间展开为 $v^2 t^2+O(t^3)$；长时间为 $v^2t/\lambda+O(1)$，即扩散常数 $v^2/(2\lambda)$ 的线性方差。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**练习 14.4 题解。** 级数给 $I_0(w)\to1$ 和 $I_1(w)/w\to1/2$。以 $w=\lambda\sqrt{t^2-(x/v)^2}$ 代入，得内部密度趋于 $\lambda e^{-\lambda t}(1+\lambda t/2)/(2v)$。一个有限密度值对单点积分为零；端点的非零原子仍需单独列出。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**练习 14.5 题解。** 末速与初速相同等价于 $N_t$ 为偶数。由偶次 Poisson 级数，其概率为 $e^{-\lambda t}\cosh(\lambda t)$。所以条件在偶次数上，零次概率为 $1/\cosh(\lambda t)$。除概率为零的重合时刻外，有换向即两种速向都持续正时间，故 $\{|X_t|=vt\}$ 等价于没有换向；边缘位置的相应条件概率正是这个值。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**练习 15.1 题解。** 在 $\theta=0$，$D=\lambda$，故括号等于 $e^{\lambda t}$。近零时 $D=\lambda+(v^2/2\lambda)\theta^2+O(\theta^4)$，且 $\lambda/D=1-(v^2/2\lambda^2)\theta^2+O(\theta^4)$。代回得到二阶系数
$$
\frac{v^2t}{2\lambda}-\frac{v^2}{2\lambda^2}e^{-\lambda t}\sinh(\lambda t).
$$
乘以二并用对称性给的均值零，方差为 $v^2(t/\lambda-(1-e^{-2\lambda t})/(2\lambda^2))$，和上一章相同。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**练习 15.2 题解。** 非负区间上 $I$ 递增，闭集 $[v/2,\infty)$ 的上界为 $-I(v/2)$。开集 $(v/2,\infty)$ 是该事件的子集，由右连续性有相同速率下界。故 $t^{-1}\log\mathbb P(X_t/t\ge v/2)\to-\lambda(1-\sqrt3/2)$。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**练习 15.3 题解。** 等于 $v$ 恰好要求从正速出发并保持无换向，概率为 $e^{-\lambda t}/2$；超出 $v$ 因速度上界不可能，概率为零。前者的对数速率是 $-\lambda$，后者为负无穷，分别与 $I(v)=\lambda$、$|w|>v$ 时 $I(w)=+\infty$ 一致。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**练习 15.4 题解。** 要求 $\psi'(\theta)=v/2$。由 $\psi'(\theta)=v^2\theta/\sqrt{\lambda^2+v^2\theta^2}$，可解得 $\theta=\lambda/(v\sqrt3)$。若目标为 $-v/2$ 则取负号。定理证明中的双侧 Chernoff 估计保证各自的倾斜平均速度向所选值集中。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**练习 15.5 题解。** 若把 $\lambda w^2/(2v^2)$ 越界用于 $w=v$，会估计出 $\lambda/2$，而无换向的精确概率指数代价是 $\lambda$。抛物线只在 $w/v$ 接近零时近似真函数；在前缘，更高阶项不能再忽略，且端点质量具体由无需换向的离散事件给出。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**16.1。** 从正速度状态到负速度状态的单位时间平均概率流是 $a\pi_+$，反向是 $b\pi_-$；平衡使二者相等，再用和为一得到 $(b/(a+b),a/(a+b))$。代入数值，$u=3(1-4)/5=-9/5$，$D=4\cdot9\cdot4/5^3=144/125$，极限方差 $2D=288/125$。偏向负方向是因正速度比负速度更快换走，不是负向速度的绝对值更大。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**16.2。** 记 $C_0=4c^2ab/s^2$。驻定协方差为 $C_0e^{-s|r-v|}$，故
$$
\operatorname{Var}X_t=2C_0\int_0^t(t-\tau)e^{-s\tau}\,d\tau
=2C_0\left(\frac{t}{s}-\frac{1-e^{-st}}{s^2}\right).
$$
对称性使平方区域可折成两块三角区域；上式的系数二来自这一步。除以 $t$ 后极限为 $2C_0/s=2D$。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**16.3。** 在（16.3）中常数项和根号项是偶函数，剩下两份相反的一次项，求差为 $dw/c$。数值上 $I(0)=5/2-2=1/2$、$I(c)=4$、$I(-c)=1$。正向前缘代价更大，对应从正速度出发一直没换向的指数衰减更快。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**16.4。** 在 $w=u$ 时，$w/c=-d/s$，且 $s^2-d^2=4ab$，根号为 $2\sqrt{ab}/s$。代入（16.3），得到 $s/2-d^2/(2s)-2ab/s=0$。在 $|w|<c$ 求导两次得
$$
I''(w)=\frac{\sqrt{ab}}{c^2(1-(w/c)^2)^{3/2}},
$$
故 $I''(u)=s^3/(8c^2ab)=1/(2D)$，中心的二阶代价是 $(w-u)^2/(4D)$。这一值和极限高斯方差一致，但并不单独证明高斯极限。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**16.5。** 指数分布的首次跳跃时间严格为正几乎处处，因而有一段非零时间花在负速度，时间平均不可能恰为 $c$。但对 $t>1$，让粒子在 $[0,1]$ 内跳到正速度，并且直到 $t$ 不再跳，其概率为
$$
\int_0^1 b e^{-bv}e^{-a(t-v)}\,dv
=e^{-at}b\int_0^1e^{(a-b)v}\,dv .
$$
这些轨迹的平均速度至少 $c-2c/t$，所以对足够大的 $t$ 落入任何包含 $c$ 的开邻域。该事件保留指数率 $-a$，即使确切端点的原子消失。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**17.1。** 当 $k=0$，$M_k=Q,\ \psi(k)=0$，可取常向量 $h=\mathbf 1$，故 $Q_k=Q$。显式式子给 $r=s/2,\ q=-d/2$，于是 $r-q=a,\ r+q=b$。式（17.4）中指数是零、比值为一，路径律也未改变。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**17.2。** 要使 $u_k=0$，必须 $q=0$，故 $k=d/(2c)$。于是 $r=\sqrt{ab}$，两跳率都为 $\sqrt{ab}$，新链的两边停留时间同律。原链的代价为 $I(0)=s/2-\sqrt{ab}=(\sqrt a-\sqrt b)^2/2$。它在不对称时严格为正，说明零平均速度在原链中不是平常行为。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**17.3。** 令 $q/r=1/2$，联立 $r^2=q^2+ab$ 得 $q=\sqrt{ab}/\sqrt3$、$r=2\sqrt{ab}/\sqrt3$。因此 $a_k=\sqrt{ab}/\sqrt3,\ b_k=\sqrt{3ab}$，平衡正速度概率为 $b_k/(a_k+b_k)=3/4$。因为速度取相反且绝对值相同的两个值，要有正的平均速度，时间份额就应偏向正速度，而不是各占一半。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**17.4。** 原路径密度是 $a e^{-av}e^{-b(t-v)}$，新路径密度是 $a_k e^{-a_kv}e^{-b_k(t-v)}$。比值的跳率部分为 $a_k/a=h_-/h_+$，正是末态负、初态正的因子。两个出发率差分别为 $a_k-a=\psi(k)-kc$、$b_k-b=\psi(k)+kc$。故停留部分的指数是
$$
-[\psi(k)-kc]v-[\psi(k)+kc](t-v)
=-\psi(k)t+kc(2v-t).
$$
由于位移 $X_t=cv-c(t-v)$，这个指数正好是式（17.4）的位移部分。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**17.5。** 当 $m=w/c\uparrow1$，式（16.4）给 $k_w\to+\infty$，于是 $q\to+\infty$、$b_{k_w}=r+q\to+\infty$、$a_{k_w}=ab/(r+q)\to0$。每个有限 $k$ 下两跳率严格为正，平衡时负速度仍有正概率，故平均只能严格小于 $c$。原链达到精确的 $X_t/t=c$ 要求全程在正速度，在正方向初态权重为 $\pi_+$ 时事件概率为 $\pi_+e^{-at}$。这份端点概率不等于某一条有限参数的改权链所给的典型值。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

圆上任一点经整圆旋转得到全部点，均匀角度给归一化圆周测度，所以 $Q_{12}f=\int f\,d\sigma_2$，且 $Q_{12}^k=Q_{12}$ 对每个 $k\ge1$。此时总率一，故 (18.2) 化为 $P_tf=e^{-t}f+(1-e^{-t})\int f\,d\sigma_2$。对任意初始测度 $\nu_0$ 作期望可知 $\nu_t=e^{-t}\nu_0+(1-e^{-t})\sigma_2$；也可理解为尚未跳跃与至少跳了一次这两种情形。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

凡选到含 $i$ 的坐标对，旋转后该坐标的角度平均为零，因为正弦、余弦整周期积分均为零；其余坐标对保持 $v_i$。共有 $N-1$ 个含 $i$ 的对，每个在生成元中的率为 $1/(N-1)$，故 $\mathcal L_Nv_i=-v_i$，进而 $\mathbb E v_i(t)=e^{-t}\mathbb E v_i(0)$。总坐标和通常也随跳跃变化，其期望同样衰减；固定的只是平方和，不是第三章物理碰撞中的总动量。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

当 $N=3$，二阶松弛率为 $3/4$，初态平方值为 $(3,0,0)$。故
$$
 \mathbb E v_1(t)^2=1+2e^{-3t/4},\qquad
 \mathbb E v_2(t)^2=\mathbb E v_3(t)^2=1-e^{-3t/4}.
$$
总和恒三。初始 $M_4=9$，平衡值 $3N^2/(N+2)=27/5$，四阶率 $5/8$，因此 $\mathbb E M_4(v(t))=27/5+(18/5)e^{-5t/8}$。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

Cauchy–Schwarz 给 $N^2=(\sum_i v_i^2)^2\le N\sum_i v_i^4$，故 $M_4/N\ge1$；全部 $|v_i|=1$ 时取等。另一方面 $M_4\le(\sum_i v_i^2)^2=N^2$，所有能量集中在单一坐标时取等，所以 $M_4/N\le N$。对 $N\ge2$，$3N/(N+2)>1$ 且 $3N/(N+2)<N$，所以平衡期望在两界之间。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

令 $f=M_4-3N^2/(N+2)$。其平衡均值为零（由 (18.5) 对不变测度积分），且由练习 18.4 可知 $M_4$ 非常数，所以 $f$ 非零平方可积。式 (18.5) 给 $Kf=(N+2)f/[4(N-1)]$，故其 Rayleigh 商恰为 $(N+2)/(4(N-1))$，由下确界定义有 $0\le g_N\le (N+2)/(4(N-1))$，下界零来自 (18.3)。此例只提供一个上界，尚未控制与常数正交子空间内的全部其他模态，不能由单个特征值证明谱隙恰等于该数。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

代入 (19.2)，指数为零，归一常数为 $\Gamma(3/2)/(\Gamma(1)\sqrt{3\pi})=1/(2\sqrt3)$。故 $V_1$ 在 $[-\sqrt3,\sqrt3]$ 均匀，区间 $[-1,1]$ 的概率为 $1/\sqrt3$。直接积分得到
$$
 \mathbb E V_1^2=\frac1{\sqrt3}\int_0^{\sqrt3}x^2 dx=1,\qquad
 \mathbb E V_1^4=\frac1{\sqrt3}\int_0^{\sqrt3}x^4 dx=\frac95 .
$$
后者等于 (19.3) 的 $3N/(N+2)$ 在 $N=3$ 的值。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

此时指数 $(4-2-2)/2=0$，密度常数为 $\Gamma(2)/[\Gamma(1)(4\pi)]=1/(4\pi)$，支撑为半径二的圆盘内部。半径一以内的概率等于面积比 $\pi/(4\pi)=1/4$。因为联合密度的支撑是圆盘而非两个边缘区间的直积，坐标不独立。具体地，每个坐标落在 $(3/2,2)$ 的边缘概率都严格正，但二者同时落在该区间时平方和大于 $9/2>4$，实际联合概率为零。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

$r=3$，第一种分子的双阶乘因子是 $5!!=15$，第二种是 $3!!1!!=3$，故
$$
 \mathbb E V_1^6=\frac{15N^2}{(N+2)(N+4)},\qquad
 \mathbb E V_1^4V_2^2=\frac{3N^2}{(N+2)(N+4)}.
$$
固定坐标极限的矩应为独立标准高斯的 $15$ 和 $3\cdot1=3$，直接令 $N$ 趋无穷也恰得这两个数。另由 $\sum_i V_i^2=N$ 乘 $V_1^4$ 并取期望，要求
$$
 \mathbb E V_1^6+(N-1)\mathbb E V_1^4V_2^2=N\mathbb E V_1^4 .
$$
将两矩代入，左侧为 $3N^2(5+N-1)/[(N+2)(N+4)]=3N^2/(N+2)$，右侧也由四阶矩为 $3N^2/(N+2)$，恒等成立。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

共有 $k$ 项相同方差及 $k(k-1)$ 个有序异坐标协方差项。利用 (19.4) 得
$$
 \operatorname{Var}\left(\sum_{i=1}^kV_i^2\right)
  =\frac{2k(N-1)-2k(k-1)}{N+2}
  =\frac{2k(N-k)}{N+2}.
$$
若 $k=N$，结果零对应总和恒为 $N$。若 $k$ 固定而 $N\to\infty$，结果趋于 $2k$，恰是 $k$ 个独立标准正态平方的和的方差。这说明有限维负相关虽然单对量小，却会在所有坐标求和时消除全部总能量涨落。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

选有界可测函数 $\psi(v)=\mathbf1_{\{|v|\le1\}}$，经验均值正是所求比例。推论 19.4 给其均方收敛于 $\mathbb P(|G_1|\le1)=2\Phi(1)-1$，其中 $\Phi$ 为标准正态分布函数。由 Chebyshev 不等式也有概率收敛。指标函数在两端点不连续，但本章证明用的是总变差收敛；对任意有界可测函数，期望误差仍随总变差距离趋零，所以不需要函数连续。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**20.1 解。** 对 $\varphi(x)=x$，$m_\varphi=0,k_\varphi=\mathbb E G=0$，所以 $\Sigma_\varphi=\operatorname{Var}G=1$。经验速度均值未被能量约束直接固定。对 $\varphi(x)=x^2$，$m_\varphi=1,k_\varphi=2\mathbb E G^2=2$，故
$$
 \Sigma_\varphi=\operatorname{Var}(G^2)-2^2/2=2-2=0 .
$$
这与能量球上 $A_N(x^2)=N^{-1}\sum_i V_i^2=1$ 恒成立一致，经验平方的中心化涨落甚至在每个有限 $N$ 就为零。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**20.2 解。** $\varphi(x)=x^3$ 时 $m=0$，$k=3\mathbb E G^3=0$（奇数阶矩为零）。标准正态的六阶矩为15，所以 $\operatorname{Var}(G^3)=15$，中心极限为
$$
 \sqrt N\,N^{-1}\sum_iV_i^3\xrightarrow{\mathrm d}\mathcal N(0,15).
$$
独立标准高斯的经验三阶矩具有相同极限，因为三阶观测与能量方向 $G^2-1$ 的协方差为零。该结果仅说明这个观测的极限方差不变，并不意味整个有限球面样本的联合分布是独立分布。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**20.3 解。** $m=3,k=12$，由 (20.3) 得中心化修正变量
$$
 G^4-3-6(G^2-1)=G^4-6G^2+3.
$$
其均值为 $3-6+3=0$。平方展开并代入高斯偶次矩，
$$
 \mathbb E(G^8-12G^6+42G^4-36G^2+9)
 =105-180+126-36+9=24.
$$
因此能量固定使四阶经验统计的中心极限方差由独立样本的 $\operatorname{Var}(G^4)=96$ 降到24，恰减去了 $k^2/2=72$。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**20.4 解。** 两个观测都是奇函数，均值零，并且乘能量方向 $G^2-1$ 后仍然是奇函数，所以 $k_{\varphi_1}=k_{\varphi_2}=0$。未约束下的协方差分别由 $\mathbb E G^2=1$、$\mathbb E G^6=15$、$\mathbb E G^4=3$ 给出：
$$
 \Sigma=\begin{pmatrix}1&3\\3&15\end{pmatrix}.
$$
因两观测在能量方向的投影都为零，(20.4) 中的全部修正项都消失。由推论20.2，这是联合中心正态的协方差矩阵。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**20.5 解。** $\varphi(x)=x^2-1+cx^4$ 的标准高斯均值为 $3c$，$k=2+12c$。对任意球面样本，
$$
 A_N(\varphi)=N^{-1}\sum_i(V_i^2-1)+cN^{-1}\sum_iV_i^4
 =cN^{-1}\sum_iV_i^4.
$$
因此原观测添加能量中心项不会改变任何一个有限样本的经验均值，中心极限方差为 $24c^2$。也可核对 (20.3) 的修正变量：
$$
 \varphi(G)-3c-(1+6c)(G^2-1)
 =c(G^4-6G^2+3).
$$
它的方差同样为 $24c^2$。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**21.1 解。** 各坐标平均为零，对角方差为一，不同坐标协方差为 $-1/(4-1)=-1/3$。因此协方差矩阵为
$$
 \begin{pmatrix}
 1&-1/3&-1/3&-1/3\\
 -1/3&1&-1/3&-1/3\\
 -1/3&-1/3&1&-1/3\\
 -1/3&-1/3&-1/3&1
 \end{pmatrix}
 =\frac43\left(I-\frac14\mathbf1\mathbf1^{\mathsf T}\right).
$$
每行的元素和为 $1-3\cdot(1/3)=0$，因此乘全一向量得到零。这正对应总速度恒为零、沿该方向没有涨落；超平面中的三个正交方向的特征值为 $4/3$。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**21.2 解。** 对 $\varphi(x)=x$，有 $m=0,l=1,k=0$，故 $\widetilde\Sigma=1-1=0$。对 $\varphi(x)=x^2$，有 $m=1,l=2\mathbb E G=0,k=2\mathbb E G^2=2$，故
$$
 \widetilde\Sigma=\operatorname{Var}(G^2)-0-2^2/2=2-2=0.
$$
有限样本上，总和固定给 $N^{-1}\sum_i V_i=0$，总平方和固定给 $N^{-1}\sum_iV_i^2=1$，二者的中心化经验观测都恒为零。这印证了两个约束方向的极限方差必须为零。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**21.3 解。** 对立方观测，$m=0,l=3,k=0$，双约束修正变量为 $G^3-3G$。其均值为零，方差为
$$
 \mathbb E(G^6-6G^4+9G^2)=15-18+9=6.
$$
只固定能量时，因为 $k=0$，能量方向无投影，中心极限方差仍为十五；额外的总速度约束删去 $l^2=9$ 后才得到六。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**21.4 解。** 两个多项式的均值均为零：三阶为奇函数，四阶观测的均值为 $3-6+3=0$。$\varphi_1=G^3-3G$ 与 $G$ 的内积为 $3-3=0$，与 $G^2-1$ 的内积因奇偶性为零。$\varphi_2=G^4-6G^2+3$ 与 $G$ 的内积因奇偶性为零，与 $G^2-1$ 的内积为 $15-7\cdot3+9-3=0$。故双约束对它们没有新增投影项。前两题及第20章习题计算过其方差分别为六和二十四；由于一奇一偶，二者乘积的高斯期望为零。联合中心极限协方差为
$$
 \widetilde\Sigma=\operatorname{diag}(6,24).
$$
极限正态的两个坐标不相关亦独立，但有限 $N$ 的两经验观测未必独立。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**21.5 解。** $m=\mathbb E(G^2+G^3)=1$；$\varphi'(G)=2G+3G^2$，所以 $l=3$，$k=2$。原方差由奇偶性无交叉协方差，为 $\operatorname{Var}(G^2)+\operatorname{Var}(G^3)=2+15=17$。双约束方差为
$$
 17-3^2-2^2/2=6,
$$
而只固定能量时方差为 $17-2^2/2=15$。在两个模型上，经验平方恒为一，所以以极限均值一为中心后只剩经验立方；双约束相对单能量约束额外删除了立方观测在 $G$ 方向上的投影 $3G$，方差因此再减少九。

</div>

## 第二十二章　能量球面的增长维边际及高斯近似的比例极限

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

$N-k=980>2$，由定理直接得

$$
d_{\rm TV}\le1-\sqrt{980/1000}\exp(-13/5880)
=1-\sqrt{49/50}\exp(-13/5880).
$$

此时 $m=k/2=10$，最大点 $t_*=m+1=11$。因 $t=|x|^2/2$，似然比最大值在平方半径为 $22$ 的球面上取得。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

若 $k=\lfloor N^{3/4}\rfloor$，则 $k/N=O(N^{-1/4})$ 且 $(N-k)^{-1}=O(N^{-1})$，显式上界为 $O(N^{-1/4})\to0$。若改为 $k=\lfloor N/2\rfloor$，则 $k/N\to1/2$，上界的首项趋向 $1-1/\sqrt2$ 而非零，已经不能推出收敛。定理22.2 进一步给出真正的极限为两种不同方差正态之间的总变差，严格为正。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

$\lambda=1-\alpha=1/2$。密度比为 $\sqrt2 e^{-z^2/2}$，与一相交时 $z^2=\log2$，所以交点为 $z=\pm\sqrt{\log2}$。较窄的正态在两交点间密度较大，故极限等于

$$
2\left[\Phi(\sqrt{2\log2})-\Phi(\sqrt{\log2})\right]>0.
$$

严格不等式来自 $\Phi$ 严格递增。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

记 $B=T/n$，其密度为 $x^{m-1}(1-x)^{b-1}/\mathrm B(m,b)$。利用 $\mathrm B(m,b)=\Gamma(m)\Gamma(b)/\Gamma(m+b)$ 和 Gamma 递推，得

$$
\mathbb E B=\frac{\mathrm B(m+1,b)}{\mathrm B(m,b)}=\frac mn,\qquad
\mathbb E B^2=\frac{m(m+1)}{n(n+1)}.
$$

所以 $\operatorname{Var}B=mb/[n^2(n+1)]$，乘回 $n$ 得 $\mathbb E T=m$、$\operatorname{Var}T=mb/(n+1)$。若 $k=N-\lfloor\sqrt N\rfloor$，则 $b=\lfloor\sqrt N\rfloor/2$、$n=N/2$，从而 $\operatorname{Var}_P(Z_N)=b/(n+1)\sim N^{-1/2}$，而高斯一侧始终为一。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

对非负实数逐点有 $|f-g|=f+g-2\min(f,g)$。积分并使用两密度的总积分均为一，得所需表达式。若 $f\le Mg$ 且 $M\ge1$，则 $f/M\le g$ 也不超过 $f$，故 $\min(f,g)\ge f/M$，积分即得 $d_{\rm TV}\le1-1/M$。

取 $g(x)=1$（$0\le x\le1$），$f(x)=M\mathbf1_{[0,1/M]}(x)$。二者均为概率密度且满足 $f\le Mg$，交集处 $\min(f,g)=1$，其余处为零，故 $\int\min(f,g)=1/M$。等号达到，即单凭比值上界不能给出更小的普遍总变差界。

</div>

## 第二十三章　分块能量的 Dirichlet 分布与向量涨落

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

形状参数为 $(1,2,3)$，总参数为六。由于 $\Gamma(6)=120$、$\Gamma(1)\Gamma(2)\Gamma(3)=2$，密度为

$$
f(x,y)=60y(1-x-y)^2,\qquad x>0,y>0,x+y<1.
$$

积分时先固定 $y$，将 $x$ 从零积分到 $1-y$，得到 $60y(1-y)^3/3=20y(1-y)^3$。再对 $0<y<1$ 积分，值为 $20\mathrm B(2,4)=20(1!\,3!)/5!=1$，密度归一。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

均值为 $(2,4,6)$。比例向量 $\beta=(1/6,1/3,1/2)$、系数 $2N^2/(N+2)=144/7$，因此

$$
\operatorname{Cov}(E)=\frac17
\begin{pmatrix}
20&-8&-12\\
-8&32&-24\\
-12&-24&36
\end{pmatrix}.
$$

三行的和分别为 $20-8-12=0,\ -8+32-24=0,\ -12-24+36=0$，与总能量固定一致。方差 $\operatorname{Var}(E_1-E_2)=(20+32-2(-8))/7=68/7$。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

原参数为 $(1,2,1,4)$。令 $W=P_1+P_2$，$Z=P_1/(P_1+P_2)$，$Q=P_3/(P_3+P_4)$。总参数合为 $3,5$，因此

$$
W\sim\operatorname{Beta}(3,5),\quad
Z\sim\operatorname{Beta}(1,2),\quad
Q\sim\operatorname{Beta}(1,4),
$$

三者由分级独立拆分命题相互独立。$P_1=WZ$，故 $\mathbb EP_1=(3/8)(1/3)=1/8$，也等于第一块的维数除以总维数 $2/16$。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

带入 $\beta^*=(1/4,1/4,1/2)$，

$$
\Sigma=\frac18
\begin{pmatrix}
3&-1&-2\\
-1&3&-2\\
-2&-2&4
\end{pmatrix}.
$$

向量 $(1,1,1)$、$(1,-1,0)$、$(1,1,-2)$ 两两正交，逐一乘上矩阵，得到本征值 $0,1/2,3/4$。零空间是全一方向。前两个块标准化比例差对应向量 $(1,-1,0)$，其极限方差为 $(1/2)\|(1,-1,0)\|^2=1$。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

实际比例满足 $\beta_1(N)=1/2+N^{-1/4}+O(N^{-1})\to1/2$。定理23.4 给出 $\sqrt N(P_1-\beta_1(N))$ 依分布趋于中心方差 $2(1/2)(1/2)=1/2$ 的正态。这个序列因而是紧的。若改以 $1/2$ 为中心，

$$
\sqrt N(P_1-1/2)
=\sqrt N(P_1-\beta_1(N))+N^{1/4}+O(N^{-1/2}).
$$

第一项依概率有界，第二项趋于正无穷，所以其和依概率趋于正无穷。具体地，对任意固定 $M$，事件该和不超过 $M$ 会要求第一项小于一个趋于负无穷的阈值，概率由紧性趋零。由此可知仅有比例收敛不能无条件替换涨落中心。

</div>

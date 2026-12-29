# #h-11b57c60d4399589 带权计数与实际路程

推论 #h-f814250303a6dcbf（原推论10.3）：若 $u:A\to[0,\infty]$ 是 Borel 函数，则
$$
\int_A u(t)|\gamma'(t)|\,dt
=\int_{\mathbb R^n}\sum_{\substack{t\in A\\\gamma(t)=y}}u(t)\,d\mathcal H^1(y).
\tag{10.4}
$$
**证明。** 对 $u=\mathbf1_B$ 用 (10.3)，再线性扩到非负简单函数，最后单调逼近即可。零测的坏像之外，纤维的加权和有可数块上的表示；在其余纤维上把非负和理解为有限子和的上确界，不影响积分。左边也可视为对测度 $|\gamma'|dt$ 的积分，零速度集不贡献。

在 $A=I$ 时，参数长度 $\ell(\gamma)$ 等于 (10.3) 左边。绝对连续性和 $\gamma(v)-\gamma(u)=\int_u^v\gamma'(t)\,dt$ 使每份分割的距离和都不超过 $\int_I|\gamma'|$。反方向，记 $L(t)=\ell(\gamma|_{[a,t]})$。参数长度可在 $s$ 处分段相加：插入 $s$ 不减少原距离和，而各段接近其上确界的划分可拼接。故 $L$ 和 $\gamma$ 有一样的 Lipschitz 上界，并且 $L(t+h)-L(t)\ge|\gamma(t+h)-\gamma(t)|$（$h>0$）。在两者均可微处取右导数，得 $L'(t)\ge|\gamma'(t)|$。再用 $L$ 绝对连续，故 $\ell(\gamma)=\int_I L'\,dt\ge\int_I|\gamma'|\,dt$。两边合起来就是等式。

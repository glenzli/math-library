# #h-dd46cd0426a6b2ca Minkowski 正交线的生成元

教材来源为 Git 修订 `37c3c1b29ead8fc126872ee508b73188422f7a03` 的 `books/mathematical-relativity/01_minkowski_plane_and_lorentz_transformations.md`。沿用 @h-b56c8272bc809b26 的线性配对和 @h-17fd0bb367bce92e 的三种非零向量类型。

习题 #h-79c6eeff635f3cc5（正交线、类型和自身张成线）：给定非零 $u=(t,x)$，令 $u^\perp=\{v:B(u,v)=0\}$。证明 $u^\perp=\{\lambda(x,t):\lambda\in\mathbb R\}$，比较其中非零向量与 $u$ 的类型，并给出 $u^\perp=\mathbb R u$ 的充要条件。

解答 #h-7cc6e904702bd1ba（对应 @h-79c6eeff635f3cc5）：写 $v=(s,y)$，则正交方程是 $ts-xy=0$。若 $t\ne0$，取 $\lambda=y/t$；若 $t=0$，由 $u\ne0$ 知 $x\ne0$，方程推出 $y=0$，取 $\lambda=s/x$。反过来每个这样的倍数都满足正交方程。对其中非零的 $v$，$\lambda\ne0$，且 $q(v)=-\lambda^2q(u)$，因此类时和类空互换，类光仍为类光。两条线相等蕴含 $u\in u^\perp$，即 $q(u)=0$。反之若 $q(u)=0$，非零 $u$ 属于由 $(x,t)$ 张成的直线，故它张成同一条线。

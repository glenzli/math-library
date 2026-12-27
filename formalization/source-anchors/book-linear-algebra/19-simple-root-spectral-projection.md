# #h-2b5c34265972e1b0 简单特征根处的代数谱投影

定理 #h-3384339c45b0408d（简单特征根处的代数谱投影）：设 $A\in\mathbb C^{n\times n}$，$n\ge1$，且 $\lambda$ 是 $p_A(z)=\det(zI-A)$ 的简单根，即 $p_A(\lambda)=0$ 且 $p'_A(\lambda)\ne0$。令 $R(z)=\sum_{k=0}^{n-1}z^{n-1-k}M_k=\operatorname{adj}(zI-A)$，其中 $M_k$ 来自 Faddeev–LeVerrier 递推。则 $P_\lambda=R(\lambda)/p'_A(\lambda)$ 的像为 $\ker(A-\lambda I)$，核为其他广义特征空间之和，且
$$
P_\lambda^2=P_\lambda,\qquad AP_\lambda=P_\lambda A=\lambda P_\lambda,
\qquad \operatorname{rank}P_\lambda=1,\qquad \operatorname{tr}P_\lambda=1.
$$

证明：在 $\lambda$ 处对伴随恒等式取值，得 $R(\lambda)$ 的像包含于 $\lambda$ 特征空间，并得两侧交换等式。对任意 $Av=\lambda v$，在 $\mathbb C[X]$ 中有 $(X-\lambda)R(X)v=p_A(X)v$。逐坐标求导后在 $\lambda$ 处取值，得到 $R(\lambda)v=p'_A(\lambda)v$，故归一化后在该特征空间上为恒等。简单根的广义特征空间就是一维的特征空间。对 $\mu\ne\lambda$，关系 $P_\lambda(A-\mu I)=(\lambda-\mu)P_\lambda$ 表明 $P_\lambda$ 消去 $\mu$ 的广义特征空间。由所有广义特征空间张成全空间，核就是这些其他空间之和。投影的一维像给出秩与迹。$\square$

教材来源为 `60824fdc9169614e9c27d38686b90b4f7387a47f` 中 `books/linear-algebra/200_faddeev_leverrier_and_adjugate_projections.md` 的第 84–99 行。第 78–82 行定义归一化，第 43–59 行给出 $R(z)$ 的全域展开。
